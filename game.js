/* Ringfall. Vanilla canvas game. No deps, no assets, no network.
   The simulation half of this file runs unchanged in Node, so the fairness
   and balance numbers measured headless come from the same code the player plays. */
(function (root, factory) {
  var api = factory();
  if (typeof module === 'object' && module.exports) { module.exports = api; }
  root.Ringfall = api;
  if (typeof document !== 'undefined') {
    function start() {
      var el = document.getElementById('game');
      if (el) { api.boot(el); }
    }
    if (document.readyState === 'loading') {
      document.addEventListener('DOMContentLoaded', start);
    } else {
      start();
    }
  }
})(typeof globalThis !== 'undefined' ? globalThis : this, function () {
  'use strict';

  var TAU = Math.PI * 2;

  var CFG = {
    STEP: 1 / 120,          // fixed simulation step, every frame rate
    MAX_FRAME: 0.25,        // clamp a stalled frame
    FLIP_TIME: 0.14,        // seconds to cross between rings
    RAMP: 55,               // seconds to reach full difficulty
    OMEGA_MIN: 1.50,        // rad/s at t=0
    OMEGA_MAX: 2.75,        // rad/s late in a run
    R_IN: 0.60,             // ring radii, 1.0 = half the playfield
    R_OUT: 0.92,
    SHRINK: 0.09,           // how much the rings contract over the ramp
    PROBE_R: 0.0246,
    ORB_R: 0.030,
    GRAZE_ANG: 0.110,       // extra angle beyond contact that counts as a graze
    GRAZE_PAD: 0.055,       // extra radial slack for a graze
    LOOKAHEAD: 5.85,        // radians of layout generated ahead of the probe
    DESPAWN: 0.34,          // radians behind the probe before a shard is removed
    RESTART_LOCK: 0.32,     // dead time before a tap can restart
    STREAK_GRACE: 2.0,      // seconds before the streak starts to decay
    STREAK_DECAY: 0.35,     // seconds per point lost
    MULT_STEP: 0.25,
    MULT_MAX: 4.5,
    PASSIVE: 4,             // score per second for staying alive
    ORB_BAIT: 34,
    ORB_SAFE: 10,
    GRAZE: 20,
    SHARD_SIZES: [[0.040, 0.032], [0.050, 0.038]]  // [angular half width, radial half height]
  };

  var BEST_KEY = 'ringfall.best.v1';

  function clamp(v, a, b) { return v < a ? a : (v > b ? b : v); }
  function lerp(a, b, t) { return a + (b - a) * t; }
  function easeOut(t) { var u = 1 - t; return 1 - u * u * u; }

  function omegaAt(t) { return lerp(CFG.OMEGA_MIN, CFG.OMEGA_MAX, easeOut(clamp(t / 90, 0, 1))); }
  function shrinkAt(t) { return 1 - CFG.SHRINK * clamp(t / CFG.RAMP, 0, 1); }
  function reactionAt(t) {
    // the flip window a player is given, in seconds. Tightens to 170ms over the
    // ramp, then keeps squeezing slowly so a run always ends eventually.
    if (t <= CFG.RAMP) { return lerp(0.50, 0.17, clamp(t / CFG.RAMP, 0, 1)); }
    return 0.17 * (1 - 0.34 * clamp((t - CFG.RAMP) / 60, 0, 1));
  }

  function mulberry32(a) {
    return function () {
      a |= 0; a = a + 0x6D2B79F5 | 0;
      var t = Math.imul(a ^ a >>> 15, 1 | a);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
  }

  function readBest() {
    try {
      var v = parseInt(window.localStorage.getItem(BEST_KEY), 10);
      return isFinite(v) && v > 0 ? v : 0;
    } catch (e) { return 0; }
  }
  function writeBest(v) {
    try { window.localStorage.setItem(BEST_KEY, String(v)); } catch (e) { /* private mode */ }
  }

  // ---------------------------------------------------------------- simulation

  function createSim(opts) {
    opts = opts || {};
    var sim = {};
    var rnd = mulberry32(opts.seed === undefined ? 1 : opts.seed);

    var s, lastShard, runLen, genA, prevAngle, prevR;
    var best = opts.best || 0;   // survives resets; the run's own state does not

    function hitAng(sh, r) { return sh.w + CFG.PROBE_R / r; }

    function ringR(i) { return i === 1 ? s.rOut : s.rIn; }

    function reset() {
      s = {
        t: 0,
        running: true,
        deadT: 0,
        angle: 0,
        ring: 1,               // 0 inner, 1 outer
        r: CFG.R_OUT,
        rIn: CFG.R_IN,
        rOut: CFG.R_OUT,
        flipping: false,
        omega: omegaAt(0),
        shards: [],
        orbs: [],
        score: 0,
        streak: 0,
        mult: 1,
        lastPickup: -99,
        decayT: 0,
        grazes: 0,
        grazeFx: null,
        pickupFx: null,
        orbsGot: 0,
        baitGot: 0,
        flips: 0,
        best: best,
        newBest: false,
        hitShard: null,
        gapLog: []
      };
      lastShard = null;
      runLen = 0;
      genA = 0;
      prevAngle = 0;
      prevR = CFG.R_OUT;
      fill();
    }

    // Layout is laid out forward along the angle axis. Each shard on ring X
    // forces the probe onto ring 1-X, so the gap before a ring change must
    // cover: leaving the hit box of the last shard, the flip's own angular
    // travel, and a reaction allowance. Same-ring repeats need no flip.
    function placeShard() {
      var arrive = s.t + (genA - s.angle) / omegaAt(s.t);
      var w = omegaAt(arrive);
      var shrink = shrinkAt(arrive);
      var react = reactionAt(arrive);
      var rIn = CFG.R_IN * shrink;
      var rOut = CFG.R_OUT * shrink;

      var size = CFG.SHARD_SIZES[rnd() < 0.45 ? 1 : 0];
      var ring, gapA, repeat = false, wide = false;

      if (!lastShard) {
        ring = 1;
        gapA = 2.45;
      } else {
        repeat = runLen < 2 && rnd() < 0.34;
        ring = repeat ? lastShard.ring : 1 - lastShard.ring;
        var hitA = size[0] + CFG.PROBE_R / (ring === 1 ? rOut : rIn);
        var prevHit = lastShard.w + CFG.PROBE_R / (lastShard.ring === 1 ? rOut : rIn);
        if (repeat) {
          wide = rnd() < 0.60;
          gapA = prevHit + hitA + w * (0.20 + (wide ? 0.36 : 0));
        } else {
          gapA = (prevHit + hitA + w * (react + CFG.FLIP_TIME)) * (1 + 0.22 * rnd());
        }
      }

      var a = lastShard ? lastShard.a + gapA : gapA;
      var shard = { a: a, ring: ring, w: size[0], h: size[1], grazed: false, prev: lastShard };
      s.shards.push(shard);

      if (lastShard) {
        s.gapLog.push({
          a: lastShard.a,
          b: a,
          ringA: lastShard.ring,
          ringB: ring,
          hitA: lastShard.w + CFG.PROBE_R / (lastShard.ring === 1 ? rOut : rIn),
          hitB: shard.w + CFG.PROBE_R / (ring === 1 ? rOut : rIn),
          omega: w,
          react: react,
          arrive: arrive
        });
      }

      if (repeat) { runLen += 1; } else { runLen = 0; }
      lastShard = shard;
      genA = a;

      placeOrb(shard, w, wide, rIn, rOut);
    }

    // Two kinds of orb. The bait orb sits on the ring the probe has to leave,
    // so taking it forces the crossing late (or, on a same-ring pair, forces a
    // flip out and back): points, and real risk. The safe orb sits on the ring
    // the probe is moving to, reached by crossing early, and is worth little.
    function placeOrb(shard, w, wide, rIn, rOut) {
      var prev = shard.prev;
      if (!prev || rnd() > 0.62) { return; }
      var rr = shard.ring === 1 ? rOut : rIn;
      var prevRr = prev.ring === 1 ? rOut : rIn;
      var hitA = shard.w + CFG.PROBE_R / rr;
      var prevHit = prev.w + CFG.PROBE_R / prevRr;
      var start = prev.a + prevHit;      // angle where the previous hit box ends
      var end = shard.a - hitA;          // angle where this hit box begins
      var clearT = (shard.h + CFG.PROBE_R) / ((rOut - rIn) / CFG.FLIP_TIME);

      if (shard.ring === prev.ring) {
        if (!wide) { return; }
        s.orbs.push({ a: (start + end) / 2, ring: shard.ring, bait: true, got: false });
        return;
      }
      if (rnd() < 0.58) {
        var lateA = end - w * (clearT + 0.035);
        if (lateA > start + w * 0.10) {
          s.orbs.push({ a: lateA, ring: shard.ring, bait: true, got: false });
          return;
        }
      }
      var safeA = start + w * 0.16;
      if (safeA < end - w * 0.12) {
        s.orbs.push({ a: safeA, ring: prev.ring, bait: false, got: false });
      }
    }

    function fill() {
      var guard = 0;
      while (genA < s.angle + CFG.LOOKAHEAD && guard++ < 200) {
        placeShard();
      }
    }

    function addStreak(n) {
      s.streak = Math.max(0, s.streak + n);
      s.mult = Math.min(CFG.MULT_MAX, 1 + CFG.MULT_STEP * s.streak);
      s.lastPickup = s.t;
      s.decayT = 0;
    }

    function die(shard) {
      s.running = false;
      s.deadT = 0;
      s.hitShard = shard;
      if (s.score > best) { best = Math.floor(s.score); s.best = best; s.newBest = true; }
    }

    function flip() {
      if (!s.running) { reset(); return true; }
      s.ring = 1 - s.ring;
      s.flipping = true;
      s.flips += 1;
      return true;
    }

    function step(dt) {
      if (!s.running) { s.deadT += dt; return; }

      s.t += dt;
      var k = clamp(s.t / CFG.RAMP, 0, 1);
      s.omega = omegaAt(s.t);
      var shrink = shrinkAt(s.t);
      s.rIn = CFG.R_IN * shrink;
      s.rOut = CFG.R_OUT * shrink;

      prevAngle = s.angle;
      prevR = s.r;

      s.angle += s.omega * dt;

      var target = ringR(s.ring);
      if (s.flipping) {
        var speed = (s.rOut - s.rIn) / CFG.FLIP_TIME;
        var d = target - s.r;
        var stepR = speed * dt;
        if (Math.abs(d) <= stepR) { s.r = target; s.flipping = false; }
        else { s.r += d > 0 ? stepR : -stepR; }
      } else {
        s.r = target;
      }

      s.score += CFG.PASSIVE * dt;

      if (s.t - s.lastPickup > CFG.STREAK_GRACE && s.streak > 0) {
        s.decayT += dt;
        while (s.decayT >= CFG.STREAK_DECAY && s.streak > 0) {
          s.decayT -= CFG.STREAK_DECAY;
          s.streak -= 1;
          s.mult = Math.min(CFG.MULT_MAX, 1 + CFG.MULT_STEP * s.streak);
        }
      }

      var i, sh, dA, rr, rad;
      for (i = 0; i < s.shards.length; i++) {
        sh = s.shards[i];
        rr = ringR(sh.ring);
        dA = Math.abs(sh.a - s.angle);
        rad = Math.abs(s.r - rr);
        if (dA <= sh.w + CFG.PROBE_R / rr && rad <= sh.h + CFG.PROBE_R) {
          die(sh);
          return;
        }
        if (!sh.grazed &&
            dA <= sh.w + CFG.PROBE_R / rr + CFG.GRAZE_ANG &&
            rad <= sh.h + CFG.PROBE_R + CFG.GRAZE_PAD) {
          sh.grazed = true;
          s.grazes += 1;
          s.grazeFx = { a: sh.a, ring: sh.ring };
          s.score += CFG.GRAZE * s.mult;
          addStreak(1);
        }
      }

      for (i = 0; i < s.orbs.length; i++) {
        var o = s.orbs[i];
        if (o.got) { continue; }
        rr = ringR(o.ring);
        dA = Math.abs(o.a - s.angle);
        rad = Math.abs(s.r - rr);
        if (dA <= (CFG.ORB_R + CFG.PROBE_R * 1.3) / rr && rad <= CFG.ORB_R + CFG.PROBE_R) {
          o.got = true;
          s.orbsGot += 1;
          s.pickupFx = { a: o.a, ring: o.ring, bait: o.bait };
          s.score += o.bait ? CFG.ORB_BAIT * s.mult : CFG.ORB_SAFE;
          if (o.bait) { addStreak(2); s.baitGot = (s.baitGot || 0) + 1; }
        }
      }

      var keep = 0;
      for (i = 0; i < s.shards.length; i++) {
        if (s.shards[i].a - s.angle > -CFG.DESPAWN) { s.shards[keep++] = s.shards[i]; }
      }
      s.shards.length = keep;
      keep = 0;
      for (i = 0; i < s.orbs.length; i++) {
        if (!s.orbs[i].got && s.orbs[i].a - s.angle > -CFG.DESPAWN) { s.orbs[keep++] = s.orbs[i]; }
      }
      s.orbs.length = keep;

      fill();
    }

    sim.reset = function () { reset(); };
    sim.step = step;
    sim.flip = flip;
    sim.state = function () { return s; };
    sim.prevAngle = function () { return prevAngle; };
    sim.prevR = function () { return prevR; };
    sim.CFG = CFG;
    sim.best = function () { return best; };
    sim.omegaAt = omegaAt;
    sim.reactionAt = reactionAt;

    reset();
    return sim;
  }

  // ---------------------------------------------------------------- renderer

  var apiVersion = '2026-12-13.8';

  function boot(canvas) {
    var ctx = canvas.getContext('2d', { alpha: false });
    var sim = createSim({ seed: (Date.now() % 2147483647) || 7, best: readBest() });

    var W = 0, H = 0, DPR = 1, PX = 1, CX = 0, CY = 0, ARENA = 1, BAND = 0, BANDED = false;
    var bgGrad = null, vigGrad = null, coreGrad = null, coreKey = -1;

    var trail = [];
    var sparks = [];
    var waves = [];
    var pops = [];
    var dust = [];
    var shake = 0, flash = 0;
    var seenGraze = null, seenPickup = null, seenDead = false;
    var clock = 0;

    var COL = {
      field: '#06070b',
      accent: '#ff6a3d',
      accentHot: '#ffd7a8',
      orb: 'rgba(206,222,232,0.95)',
      dim: 'rgba(255,255,255,0.34)'
    };

    // ---- palette helpers
    function mixRGB(a, b, t) {
      return 'rgb(' + Math.round(a[0] + (b[0] - a[0]) * t) + ',' +
                      Math.round(a[1] + (b[1] - a[1]) * t) + ',' +
                      Math.round(a[2] + (b[2] - a[2]) * t) + ')';
    }
    var M_COLD = [168, 178, 194], M_WARM = [255, 106, 61], M_HOT = [255, 219, 168];
    function multColor(m) {
      var t = clamp((m - 1) / (CFG.MULT_MAX - 1), 0, 1);
      return t < 0.5 ? mixRGB(M_COLD, M_WARM, t * 2) : mixRGB(M_WARM, M_HOT, (t - 0.5) * 2);
    }
    function multT(m) { return clamp((m - 1) / (CFG.MULT_MAX - 1), 0, 1); }

    // ---- layout
    function resize() {
      DPR = Math.min(window.devicePixelRatio || 1, 2);
      W = canvas.clientWidth || window.innerWidth;
      H = canvas.clientHeight || window.innerHeight;
      canvas.width = Math.round(W * DPR);
      canvas.height = Math.round(H * DPR);
      ctx.setTransform(DPR, 0, 0, DPR, 0, 0);

      var short = Math.min(W, H);
      PX = short / 2 - Math.max(10, short * 0.028);
      CX = W / 2;
      CY = H / 2;
      ARENA = PX * CFG.R_OUT;
      BAND = Math.max(0, CY - ARENA);
      BANDED = BAND >= 62;

      bgGrad = ctx.createRadialGradient(CX, CY, 0, CX, CY, Math.max(W, H) * 0.72);
      bgGrad.addColorStop(0, '#101219');
      bgGrad.addColorStop(0.45, '#0a0b11');
      bgGrad.addColorStop(1, '#050609');

      vigGrad = ctx.createRadialGradient(CX, CY, ARENA * 0.55, CX, CY, Math.max(W, H) * 0.78);
      vigGrad.addColorStop(0, 'rgba(0,0,0,0)');
      vigGrad.addColorStop(0.6, 'rgba(0,0,0,0.28)');
      vigGrad.addColorStop(1, 'rgba(0,0,0,0.72)');

      coreKey = -1;
    }

    function coreGradientFor(rad) {
      var key = Math.round(rad);
      if (key === coreKey && coreGrad) { return coreGrad; }
      coreKey = key;
      var g = ctx.createRadialGradient(CX, CY, 0, CX, CY, Math.max(1, key));
      g.addColorStop(0, 'rgba(255,206,166,0.95)');
      g.addColorStop(0.22, 'rgba(255,150,88,0.62)');
      g.addColorStop(0.55, 'rgba(255,96,48,0.16)');
      g.addColorStop(1, 'rgba(255,80,40,0)');
      coreGrad = g;
      return g;
    }

    // ---- dust field
    function buildDust() {
      dust.length = 0;
      var i;
      for (i = 0; i < 86; i++) {
        dust.push({
          a: Math.random() * TAU,
          rad: 0.10 + Math.pow(Math.random(), 0.55) * 1.85,
          size: 0.7 + Math.random() * 1.4,
          alpha: 0.03 + Math.random() * 0.11,
          spin: (Math.random() - 0.5) * 0.030,
          drift: 0.002 + Math.random() * 0.007,
          phase: Math.random() * TAU,
          tw: 0.5 + Math.random() * 1.6
        });
      }
      for (i = 0; i < 8; i++) {
        dust.push({
          a: Math.random() * TAU,
          rad: 0.25 + Math.random() * 1.4,
          size: 1.7 + Math.random() * 1.2,
          alpha: 0.16 + Math.random() * 0.14,
          spin: (Math.random() - 0.5) * 0.018,
          drift: 0.001 + Math.random() * 0.003,
          phase: Math.random() * TAU,
          tw: 0.4 + Math.random() * 1.1
        });
      }
    }

    function xOf(a, r) { return CX + Math.cos(a) * r * PX; }
    function yOf(a, r) { return CY + Math.sin(a) * r * PX; }

    function font(size, weight) {
      return (weight || 700) + ' ' + size.toFixed(1) + 'px ui-monospace, SFMono-Regular, Menlo, Consolas, "Roboto Mono", monospace';
    }

    function spaced(text, x, y, spacing) {
      var i, w, total = 0;
      for (i = 0; i < text.length; i++) { total += ctx.measureText(text.charAt(i)).width + spacing; }
      total -= spacing;
      var cx = x - total / 2;
      for (i = 0; i < text.length; i++) {
        w = ctx.measureText(text.charAt(i)).width;
        ctx.fillText(text.charAt(i), cx + w / 2, y);
        cx += w + spacing;
      }
    }

    // ---- effects
    function spawnGraze(sh) {
      var ring = sh.ring === 1 ? sim.state().rOut : sim.state().rIn;
      var x = xOf(sh.a, ring), y = yOf(sh.a, ring);
      var i;
      for (i = 0; i < 5; i++) {
        var ang = sh.a + (Math.random() - 0.5) * 0.5;
        var spd = 40 + Math.random() * 90;
        sparks.push({
          x: x, y: y,
          vx: Math.cos(ang) * spd * 0.5 + (Math.random() - 0.5) * 60,
          vy: Math.sin(ang) * spd * 0.5 + (Math.random() - 0.5) * 60,
          life: 1, size: 1.2 + Math.random() * 1.4
        });
      }
      waves.push({ x: x, y: y, r: 4, to: 26, life: 1, color: COL.accent, width: 1.4 });
    }

    function spawnPickup(o) {
      var ring = o.ring === 1 ? sim.state().rOut : sim.state().rIn;
      var x = xOf(o.a, ring), y = yOf(o.a, ring);
      waves.push({ x: x, y: y, r: 5, to: o.bait ? 46 : 30, life: 1, color: o.bait ? COL.orb : 'rgba(255,255,255,0.8)', width: o.bait ? 2 : 1.2 });
    }

    function spawnDeath(s) {
      var x = xOf(s.angle, s.r), y = yOf(s.angle, s.r);
      var i;
      for (i = 0; i < 18; i++) {
        var ang = Math.random() * TAU, spd = 60 + Math.random() * 260;
        sparks.push({
          x: x, y: y,
          vx: Math.cos(ang) * spd, vy: Math.sin(ang) * spd,
          life: 1, size: 1.3 + Math.random() * 2.0
        });
      }
      waves.push({ x: x, y: y, r: 6, to: PX * 0.55, life: 1, color: COL.accent, width: 2.4 });
      waves.push({ x: x, y: y, r: 2, to: PX * 0.26, life: 1, color: 'rgba(255,255,255,0.85)', width: 1.6 });
    }

    function syncEffects() {
      var s = sim.state();
      if (!s.running && !seenDead) {
        seenDead = true;
        flash = 1;
        shake = 1;
        spawnDeath(s);
      }
      if (s.running) { seenDead = false; }
      if (s.grazeFx && s.grazeFx !== seenGraze) {
        seenGraze = s.grazeFx;
        spawnGraze(s.grazeFx);
        pops.push({ a: s.grazeFx.a - 0.14, r: s.r, text: '+' + Math.round(CFG.GRAZE * s.mult), life: 1, bait: false });
        if (pops.length > 6) { pops.shift(); }
      }
      if (s.pickupFx && s.pickupFx !== seenPickup) {
        seenPickup = s.pickupFx;
        spawnPickup(s.pickupFx);
      }
    }

    function tickFx(dt) {
      var i, p;
      for (i = sparks.length - 1; i >= 0; i--) {
        p = sparks[i];
        p.x += p.vx * dt;
        p.y += p.vy * dt;
        p.vx *= (1 - 2.4 * dt);
        p.vy *= (1 - 2.4 * dt);
        p.life -= dt * 1.9;
        if (p.life <= 0) { sparks.splice(i, 1); }
      }
      for (i = waves.length - 1; i >= 0; i--) {
        p = waves[i];
        p.life -= dt * 1.7;
        p.r += (p.to - p.r) * Math.min(1, dt * 9);
        if (p.life <= 0) { waves.splice(i, 1); }
      }
      for (i = pops.length - 1; i >= 0; i--) {
        pops[i].life -= dt * 1.5;
        if (pops[i].life <= 0) { pops.splice(i, 1); }
      }
      for (i = 0; i < dust.length; i++) {
        p = dust[i];
        p.a += p.spin * dt;
        p.rad += p.drift * dt;
        if (p.rad > 1.95) { p.rad = 0.08; }
      }
      if (shake > 0) { shake = Math.max(0, shake - dt * 3.4); }
      if (flash > 0) { flash = Math.max(0, flash - dt * 4.2); }
    }

    // ---- draw
    function render(alpha) {
      var s = sim.state();
      var pa = sim.prevAngle();
      var pr = sim.prevR();
      var angle = pa + (s.angle - pa) * alpha;
      var rad = pr + (s.r - pr) * alpha;
      var i, sh, o, p, t;

      ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
      ctx.fillStyle = COL.field;
      ctx.fillRect(0, 0, W, H);
      ctx.fillStyle = bgGrad;
      ctx.fillRect(0, 0, W, H);

      // dust, before the vignette so the edges fall away
      for (i = 0; i < dust.length; i++) {
        p = dust[i];
        var dx = CX + Math.cos(p.a) * p.rad * PX;
        var dy = CY + Math.sin(p.a) * p.rad * PX;
        if (dx < -4 || dx > W + 4 || dy < -4 || dy > H + 4) { continue; }
        ctx.globalAlpha = p.alpha * (0.7 + 0.3 * Math.sin(clock * p.tw + p.phase));
        ctx.fillStyle = '#dfe8f5';
        ctx.fillRect(dx, dy, p.size, p.size);
      }
      ctx.globalAlpha = 1;
      ctx.fillStyle = vigGrad;
      ctx.fillRect(0, 0, W, H);

      ctx.save();
      if (shake > 0) {
        ctx.translate((Math.random() - 0.5) * shake * 12, (Math.random() - 0.5) * shake * 12);
      }

      // the collapsing star
      var k = clamp(s.t / CFG.RAMP, 0, 1);
      var coreR = PX * (0.150 - 0.062 * k);
      var pulse = 1 + 0.05 * Math.sin(s.t * 2.7);
      ctx.globalAlpha = 1;
      ctx.fillStyle = coreGradientFor(coreR);
      ctx.beginPath();
      ctx.arc(CX, CY, coreR * pulse, 0, TAU);
      ctx.fill();
      ctx.globalAlpha = 0.5;
      ctx.strokeStyle = 'rgba(255,196,150,0.35)';
      ctx.lineWidth = 1;
      ctx.beginPath();
      ctx.arc(CX, CY, coreR * 0.34, 0, TAU);
      ctx.stroke();

      // rings: soft glow, then the hairline
      var active = s.ring;
      for (i = 0; i < 2; i++) {
        var rr = i === 1 ? s.rOut : s.rIn;
        var hot = (i === active && s.running) ? 1 : 0;
        ctx.globalAlpha = 0.05 + hot * 0.05;
        ctx.strokeStyle = hot ? 'rgba(255,214,180,0.9)' : 'rgba(190,214,255,0.9)';
        ctx.lineWidth = 11;
        ctx.beginPath();
        ctx.arc(CX, CY, rr * PX, 0, TAU);
        ctx.stroke();
        ctx.globalAlpha = 0.10 + hot * 0.10;
        ctx.lineWidth = 3.5;
        ctx.beginPath();
        ctx.arc(CX, CY, rr * PX, 0, TAU);
        ctx.stroke();
        ctx.globalAlpha = hot ? 0.55 : 0.20;
        ctx.lineWidth = 1;
        ctx.beginPath();
        ctx.arc(CX, CY, rr * PX, 0, TAU);
        ctx.stroke();
      }

      // shards
      for (i = 0; i < s.shards.length; i++) {
        sh = s.shards[i];
        var sr = sh.ring === 1 ? s.rOut : s.rIn;
        var edge = sh.a - s.angle;
        var fade = clamp(Math.min(edge + CFG.DESPAWN + 0.1, CFG.LOOKAHEAD - edge + 0.4), 0, 1);
        if (fade <= 0) { continue; }
        var wA = sh.w;
        var ax = xOf(sh.a + wA, sr), ay = yOf(sh.a + wA, sr);
        var bx = xOf(sh.a - wA, sr - sh.h), by = yOf(sh.a - wA, sr - sh.h);
        var cx2 = xOf(sh.a - wA, sr + sh.h), cy2 = yOf(sh.a - wA, sr + sh.h);
        ctx.globalAlpha = 0.10 * fade;
        ctx.fillStyle = COL.accent;
        ctx.beginPath();
        ctx.arc(xOf(sh.a, sr), yOf(sh.a, sr), 13, 0, TAU);
        ctx.fill();
        ctx.globalAlpha = 0.95 * fade;
        ctx.beginPath();
        ctx.moveTo(ax, ay);
        ctx.lineTo(bx, by);
        ctx.lineTo(cx2, cy2);
        ctx.closePath();
        ctx.fill();
      }

      // orbs
      for (i = 0; i < s.orbs.length; i++) {
        o = s.orbs[i];
        var orr = o.ring === 1 ? s.rOut : s.rIn;
        var ox = xOf(o.a, orr), oy = yOf(o.a, orr);
        var orbR = CFG.ORB_R * PX * (o.bait ? 1.15 : 0.85);
        ctx.globalAlpha = o.bait ? 0.20 : 0.10;
        ctx.fillStyle = COL.orb;
        ctx.beginPath();
        ctx.arc(ox, oy, orbR * 2.4, 0, TAU);
        ctx.fill();
        ctx.globalAlpha = o.bait ? 0.92 : 0.62;
        ctx.beginPath();
        ctx.arc(ox, oy, orbR, 0, TAU);
        ctx.fill();
        if (o.bait) {
          ctx.globalAlpha = 0.7;
          ctx.strokeStyle = COL.orb;
          ctx.lineWidth = 1;
          ctx.beginPath();
          ctx.arc(ox, oy, orbR * 2.0, 0, TAU);
          ctx.stroke();
        }
      }

      // shockwaves and pickup pulses
      for (i = 0; i < waves.length; i++) {
        p = waves[i];
        ctx.globalAlpha = clamp(p.life, 0, 1) * 0.7;
        ctx.strokeStyle = p.color;
        ctx.lineWidth = p.width * clamp(p.life + 0.2, 0, 1);
        ctx.beginPath();
        ctx.arc(p.x, p.y, p.r, 0, TAU);
        ctx.stroke();
      }

      // probe trail
      trail.push([angle, rad]);
      if (trail.length > 14) { trail.shift(); }
      for (i = 1; i < trail.length; i++) {
        t = i / trail.length;
        ctx.globalAlpha = 0.34 * t * t * (s.running ? 1 : 0.3);
        ctx.strokeStyle = '#ffffff';
        ctx.lineWidth = 1 + 3.4 * t;
        ctx.beginPath();
        ctx.moveTo(xOf(trail[i - 1][0], trail[i - 1][1]), yOf(trail[i - 1][0], trail[i - 1][1]));
        ctx.lineTo(xOf(trail[i][0], trail[i][1]), yOf(trail[i][0], trail[i][1]));
        ctx.stroke();
      }

      // probe and the flip streak
      if (s.running) {
        var px = xOf(angle, rad), py = yOf(angle, rad);
        if (s.flipping) {
          var targetR = s.ring === 1 ? s.rOut : s.rIn;
          var frac = clamp(Math.abs(s.r - targetR) / Math.max(0.001, s.rOut - s.rIn), 0, 1);
          var tx = xOf(angle, targetR), ty = yOf(angle, targetR);
          ctx.globalAlpha = 0.18 * frac;
          ctx.strokeStyle = '#ffffff';
          ctx.lineWidth = 7;
          ctx.beginPath();
          ctx.moveTo(px, py);
          ctx.lineTo(tx, ty);
          ctx.stroke();
          ctx.globalAlpha = 0.85 * frac;
          ctx.lineWidth = 1.8;
          ctx.beginPath();
          ctx.moveTo(px, py);
          ctx.lineTo(tx, ty);
          ctx.stroke();
        }
        ctx.globalAlpha = 0.10;
        ctx.fillStyle = '#ffffff';
        ctx.beginPath();
        ctx.arc(px, py, CFG.PROBE_R * PX * 4.2, 0, TAU);
        ctx.fill();
        ctx.globalAlpha = 0.24;
        ctx.beginPath();
        ctx.arc(px, py, CFG.PROBE_R * PX * 2.2, 0, TAU);
        ctx.fill();
        ctx.globalAlpha = 1;
        ctx.beginPath();
        ctx.arc(px, py, CFG.PROBE_R * PX, 0, TAU);
        ctx.fill();
      }

      // sparks
      for (i = 0; i < sparks.length; i++) {
        p = sparks[i];
        ctx.globalAlpha = clamp(p.life, 0, 1) * 0.95;
        ctx.fillStyle = COL.accentHot;
        ctx.fillRect(p.x - p.size / 2, p.y - p.size / 2, p.size, p.size);
      }

      // score pops
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      for (i = 0; i < pops.length; i++) {
        p = pops[i];
        ctx.globalAlpha = clamp(p.life, 0, 1) * 0.9;
        ctx.fillStyle = p.bait ? COL.orb : COL.accent;
        ctx.font = font(PX * 0.052, 600);
        ctx.fillText(p.text, xOf(p.a, p.r), yOf(p.a, p.r) - (1 - p.life) * PX * 0.07);
      }

      ctx.globalAlpha = 1;
      ctx.restore();

      drawHud(s, angle, rad);

      if (flash > 0) {
        ctx.globalAlpha = flash * 0.22;
        ctx.fillStyle = COL.accent;
        ctx.fillRect(0, 0, W, H);
        ctx.globalAlpha = 1;
      }
    }

    function drawHud(s, angle, rad) {
      var scoreY, scoreSize, bestY, bestSize, multY, multSize, barY, barW;

      if (BANDED) {
        scoreY = BAND * 0.62;
        scoreSize = clamp(BAND * 0.27, 26, 76);
        bestY = BAND * 0.27;
        bestSize = clamp(BAND * 0.055, 10, 15);
        multY = H - BAND * 0.34;
        multSize = clamp(BAND * 0.10, 13, 28);
        barY = H - BAND * 0.34 + multSize * 1.05;
        barW = Math.min(W * 0.46, 240);
      } else {
        scoreY = CY + PX * 0.17;
        scoreSize = PX * 0.115;
        bestY = CY - PX * 0.14;
        bestSize = PX * 0.038;
        multY = CY + PX * 0.30;
        multSize = PX * 0.052;
        barY = CY + PX * 0.365;
        barW = Math.min(PX * 0.62, 150);
      }

      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';

      if (s.running) {
        // best
        ctx.fillStyle = 'rgba(255,255,255,0.30)';
        ctx.font = font(bestSize, 600);
        spaced('BEST ' + s.best, CX, bestY, bestSize * 0.14);

        // score
        ctx.fillStyle = '#ffffff';
        ctx.font = font(scoreSize, 700);
        ctx.fillText(String(Math.floor(s.score)), CX, scoreY);

        // multiplier: colour and size climb with it, plus a bar in banded layouts
        if (s.mult > 1.02) {
          var mt = multT(s.mult);
          ctx.fillStyle = multColor(s.mult);
          ctx.font = font(multSize * (1 + 0.20 * mt), 700);
          ctx.fillText('x' + (Math.round(s.mult * 10) / 10), CX, multY);

          ctx.globalAlpha = 0.14;
          ctx.fillStyle = '#ffffff';
          ctx.fillRect(CX - barW / 2, barY, barW, 2.5);
          ctx.globalAlpha = 0.9;
          ctx.fillStyle = multColor(s.mult);
          ctx.fillRect(CX - barW / 2, barY, barW * mt, 2.5);
          ctx.globalAlpha = 1;
        }
      } else {
        ctx.fillStyle = 'rgba(4,5,8,0.52)';
        ctx.fillRect(0, 0, W, H);

        ctx.fillStyle = '#ffffff';
        ctx.font = font(PX * 0.20, 700);
        ctx.fillText(String(Math.floor(s.score)), CX, CY - PX * 0.03);

        ctx.fillStyle = s.newBest ? COL.accent : 'rgba(255,255,255,0.40)';
        ctx.font = font(clamp(PX * 0.048, 10, 22), 600);
        spaced(s.newBest ? 'NEW BEST' : 'BEST ' + s.best, CX, CY + PX * 0.11, PX * 0.012);

        var pulse2 = 0.5 + 0.5 * Math.sin(performance.now() / 300);
        ctx.globalAlpha = performance.now() - deadAtWall < CFG.RESTART_LOCK * 1000 ? 0.3 : (0.45 + 0.55 * pulse2);
        ctx.fillStyle = COL.accent;
        ctx.font = font(clamp(PX * 0.062, 11, 26), 700);
        spaced('TAP TO RETRY', CX, CY + PX * 0.235, PX * 0.012);
        ctx.globalAlpha = 1;
      }
    }

    var deadAtWall = 0;

    function doFlip() {
      var s = sim.state();
      if (!s.running) {
        // swallow the tap that killed you, so the restart is a deliberate tap
        if (performance.now() - deadAtWall < CFG.RESTART_LOCK * 1000) { return; }
        deadAtWall = 0;
      }
      sim.flip();
    }

    function onFlip(e) {
      if (e && e.cancelable) { e.preventDefault(); }
      doFlip();
    }

    var last = 0, acc = 0, lastState = null;

    function frame(now) {
      if (!last) { last = now; }
      var dt = (now - last) / 1000;
      last = now;
      if (!isFinite(dt) || dt < 0) { dt = 0; }
      if (dt > CFG.MAX_FRAME) { dt = CFG.MAX_FRAME; }
      clock += dt;
      acc += dt;

      var guard = 0;
      while (acc >= CFG.STEP && guard++ < 40) {
        sim.step(CFG.STEP);
        acc -= CFG.STEP;
        syncEffects();
      }
      tickFx(dt);

      var s2 = sim.state();
      if (!s2.running && !s2._saved) {
        s2._saved = true;
        deadAtWall = performance.now();
        if (s2.best > readBest()) { writeBest(s2.best); }
      }
      if (s2 !== lastState) { lastState = s2; trail.length = 0; sparks.length = 0; waves.length = 0; pops.length = 0; }

      render(acc / CFG.STEP);
      requestAnimationFrame(frame);
    }

    canvas.addEventListener('pointerdown', onFlip, { passive: false });
    if (!window.PointerEvent) {
      canvas.addEventListener('touchstart', onFlip, { passive: false });
    }
    window.addEventListener('keydown', function (e) {
      if (e.code === 'Space' || e.key === ' ' || e.key === 'Spacebar') {
        e.preventDefault();
        doFlip();
      }
    });
    window.addEventListener('contextmenu', function (e) { e.preventDefault(); });
    document.addEventListener('visibilitychange', function () {
      last = 0;
      acc = 0;
    });
    window.addEventListener('resize', function () { resize(); });
    window.addEventListener('orientationchange', function () { setTimeout(resize, 120); });

    buildDust();
    resize();
    if (window.ResizeObserver) {
      new ResizeObserver(resize).observe(canvas);
    }
    requestAnimationFrame(frame);

    // Test hook: lets an external harness play the real build at real frame rate.
    window.RingfallGame = {
      version: apiVersion,
      sim: sim,
      state: function () { return sim.state(); },
      flip: function () { return sim.flip(); },
      resize: resize
    };
  }

  return { VERSION: apiVersion, createSim: createSim, boot: boot, CFG: CFG, omegaAt: omegaAt, reactionAt: reactionAt };
});
