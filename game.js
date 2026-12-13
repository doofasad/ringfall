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

  // User-selected sizes, in CSS pixels at 390px on the short side.
  var TUNE_DEFAULTS = Object.freeze({orbit:330, gap:55, planet:85, ship:45,
    rockMin:40, rockMax:60, satellite:45, cell:25, outline:1});

  var CFG = {
    STEP: 1 / 120,          // fixed simulation step, every frame rate
    MAX_FRAME: 0.25,        // clamp a stalled frame
    FLIP_TIME: 0.14,        // seconds to cross between rings
    RAMP: 55,               // seconds to reach full difficulty
    INNER_SPEED: 1.12,       // inner lane angular speed relative to outer
    OMEGA_MIN: 1.10,        // rad/s at score 0, a walk before it is a run
    OMEGA_MAX: 2.75,        // rad/s at the ceiling, unchanged
    DIFF_FLAT: 220,         // points that pass before anything gets harder
    DIFF_FULL: 1150,        // points where the ceiling is reached
    ORB_GAP: 0.055,         // clear margin a cell keeps from any rock, world units
    R_IN: 0.92 * (1 - 2 * TUNE_DEFAULTS.gap / TUNE_DEFAULTS.orbit),             // ring radii, 1.0 = half the playfield
    R_OUT: 0.92,
    SHRINK: 0.09,           // how much the rings contract over the ramp
    PROBE_R: 0.0330,       // the probe is the hull now, not a point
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

  // Difficulty follows the score, not the clock: a player who is doing well
  // meets a harder field, a player who is scraping by is left alone.
  function diffAt(score) {
    var u = clamp((score - CFG.DIFF_FLAT) / (CFG.DIFF_FULL - CFG.DIFF_FLAT), 0, 1);
    return u * u * (3 - 2 * u);            // smoothstep: flat, gentle climb, ceiling
  }
  function omegaAt(score) { return lerp(CFG.OMEGA_MIN, CFG.OMEGA_MAX, diffAt(score)); }
  function shrinkAt(score) { return 1 - CFG.SHRINK * diffAt(score); }
  function reactionAt(score) {
    // the flip window a player is given, in seconds. Half a second while the
    // field is gentle, tightening to 170ms at the ceiling, then squeezing
    // slowly past it so a run always ends eventually.
    var d = diffAt(score);
    if (score <= CFG.DIFF_FULL) { return lerp(0.50, 0.17, d); }
    return 0.17 * (1 - 0.34 * clamp((score - CFG.DIFF_FULL) / (CFG.DIFF_FULL * 0.8), 0, 1));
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
        lanePhase: [0, 0],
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
        orbBlocked: 0,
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
      // Gap maths needs the speed the player will have when they get there, and
      // speed now follows score. Project the score forward along the layout at
      // this run's own scoring rate, then solve the gap against that.
      var ahead = genA - s.angle;
      var rate = s.t > 2 ? Math.max(CFG.PASSIVE, s.score / s.t) : CFG.PASSIVE;
      var w = omegaAt(s.score), proj = s.score, it;
      for (it = 0; it < 2; it++) {
        proj = s.score + (ahead / w) * rate;
        w = omegaAt(proj);
      }
      var arrive = s.t + ahead / w;
      // Budget for the faster lane even when the ship starts on the slower one.
      var fast = w * CFG.INNER_SPEED;
      var ceiling = CFG.OMEGA_MAX * CFG.INNER_SPEED;
      var shrink = shrinkAt(proj);
      var react = reactionAt(proj);
      var rIn = CFG.R_IN * shrink;
      var rOut = CFG.R_OUT * shrink;

      var size = CFG.SHARD_SIZES[rnd() < 0.45 ? 1 : 0];
      var ring, gapA, repeat = false, wide = false;

      if (!lastShard) {
        ring = 1;
        gapA = CFG.PROBE_R / CFG.R_OUT + CFG.OMEGA_MIN * 4.1;   // first hit box lands at ~4s
      } else {
        repeat = runLen < 2 && rnd() < 0.34;
        ring = repeat ? lastShard.ring : 1 - lastShard.ring;
        var hitA = size[0] + CFG.PROBE_R / ((ring === 1 ? CFG.R_OUT : CFG.R_IN) * (1-CFG.SHRINK));
        var prevHit = lastShard.w + CFG.PROBE_R / ((lastShard.ring === 1 ? CFG.R_OUT : CFG.R_IN) * (1-CFG.SHRINK));
        if (repeat) {
          wide = rnd() < 0.60;
          gapA = prevHit + hitA + fast * (0.20 + (wide ? 0.36 : 0));
        } else {
          // The projected speed tunes feel; a hard floor still guarantees a
          // flip window if a pickup jumps the score straight to the ceiling.
          var clear = Math.max(fast * (react + CFG.FLIP_TIME + CFG.STEP),
                               ceiling * (CFG.FLIP_TIME + CFG.STEP + .10));
          gapA = (prevHit + hitA + clear) * (1 + 0.22 * rnd());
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
          hitA: prevHit,
          hitB: hitA,
          omega: fast,
          react: react,
          arrive: arrive
        });
      }

      if (repeat) { runLen += 1; } else { runLen = 0; }
      lastShard = shard;
      genA = a;

      placeOrb(shard, fast, wide, rIn, rOut);
    }

    // Two kinds of orb. The bait orb sits on the ring the probe has to leave,
    // so taking it forces the crossing late (or, on a same-ring pair, forces a
    // flip out and back): points, and real risk. The safe orb sits on the ring
    // the probe is moving to, reached by crossing early, and is worth little.
    // A cell is never laid on top of a rock: a clear margin along its own lane,
    // and never at the same angular position as a rock on the other lane. The
    // layout is rejected at spawn, so no draw-order trick is needed and nothing
    // ends up hidden behind anything.
    function orbClear(a, ring, rIn, rOut) {
      var i, sh, sr, dt, orb = CFG.ORB_R * 1.7;
      for (i = 0; i < s.shards.length; i++) {
        sh = s.shards[i];
        sr = sh.ring === 1 ? rOut : rIn;
        dt = Math.abs(a - sh.a) * sr;
        if (sh.ring === ring) {
          if (dt < sh.w * sr + orb + CFG.ORB_GAP) { return false; }
        } else if (dt < 0.105) {
          return false;
        }
      }
      return true;
    }

    // Keep the cell where the design wants it, but slide it inside its own
    // window if a rock is too close. Deterministic: it never draws from the
    // layout RNG, so the shard sequence is unchanged.
    function orbFit(a, lo, hi, ring, rIn, rOut) {
      if (hi <= lo) { return null; }
      if (orbClear(a, ring, rIn, rOut)) { return a; }
      var span = hi - lo, k, c;
      for (k = 1; k <= 8; k++) {
        c = a - span * (k / 9);
        if (c >= lo && orbClear(c, ring, rIn, rOut)) { return c; }
        c = a + span * (k / 9);
        if (c <= hi && orbClear(c, ring, rIn, rOut)) { return c; }
      }
      return null;
    }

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

      var lo, hi, at;
      if (shard.ring === prev.ring) {
        if (!wide) { return; }
        lo = start + w * 0.02; hi = end - w * 0.02;
        at = orbFit((start + end) / 2, lo, hi, shard.ring, rIn, rOut);
        if (at === null) { s.orbBlocked++; return; }
        s.orbs.push({ a: at, ring: shard.ring, bait: true, got: false });
        return;
      }
      if (rnd() < 0.58) {
        var lateA = end - w * (clearT + 0.035);
        if (lateA > start + w * 0.10) {
          at = orbFit(lateA, start + w * 0.10, lateA, shard.ring, rIn, rOut);
          if (at !== null) {
            s.orbs.push({ a: at, ring: shard.ring, bait: true, got: false });
            return;
          }
          s.orbBlocked++;
        }
      }
      lo = start + w * 0.10; hi = end - w * 0.12;
      at = orbFit(start + w * 0.16, lo, hi, prev.ring, rIn, rOut);
      if (at === null) { s.orbBlocked++; return; }
      s.orbs.push({ a: at, ring: prev.ring, bait: false, got: false });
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
      var baseOmega = omegaAt(s.score);
      var shrink = shrinkAt(s.score);
      s.rIn = CFG.R_IN * shrink;
      s.rOut = CFG.R_OUT * shrink;

      prevAngle = s.angle;
      prevR = s.r;

      s.lanePhase[0] += baseOmega * CFG.INNER_SPEED * dt;
      s.lanePhase[1] += baseOmega * dt;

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

      // Blend by actual radial position; a mid-transfer reversal does not snap
      // the angular velocity to the newly requested lane.
      var radialMid = (prevR + s.r) * 0.5;
      var inner = clamp((s.rOut - radialMid) / (s.rOut - s.rIn), 0, 1);
      s.omega = baseOmega * lerp(1, CFG.INNER_SPEED, inner);
      s.angle += s.omega * dt;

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

  var apiVersion = '2026-12-13.26';

  function boot(canvas, tuning) {
    var ctx = canvas.getContext('2d', { alpha: false });
    var sim = createSim(tuning ? {seed: 29, best: 842} : { seed: (Date.now() % 2147483647) || 7, best: readBest() });
    function sizes() { return tuning ? tuning.settings : TUNE_DEFAULTS; }
    function inkWidth(base) { return base * sizes().outline / 3; }
    function previewPx(n) { return n * Math.min(W,H) / 390; }
    function shipLength() { return Math.max(3,(previewPx(sizes().ship) - inkWidth(3))/1.98); }

    var W = 0, H = 0, DPR = 1, PX = 1, CX = 0, CY = 0, ARENA = 1, BAND = 0, SIDEB = 0, HUDMODE = 'centre';
    var bgGrad = null, vigGrad = null, planetGrad = null, atmoGrad = null, planetKey = -1;

    var trail = [];
    var sparks = [];
    var waves = [];
    var streaks = [];
    var pops = [];
    var stars = [];
    var hullFlash = 0, death = null, lastJetAngle = 0;
    var HIT_STOP = .09, RETRY_AFTER = .49;
    var chroma = 0, wasFlipping = false, burstSprite = null;
    var seenGraze = null, seenPickup = null, seenDead = false;
    var clock = 0;

    // One palette. Glowing = collectable, matte = stone. Nothing else carries
    // colour: the world is blue, the player is blue, the stones are warm.
    var COL = {
      field: '#05070d',
      lane: '#2a3a50',
      laneHot: '#3d5472',
      planet: '#12324f',
      limb: '#3e8fbf',
      atmo: '#5ab4ff',
      cell: '#4ade80',
      mult: '#ffc857',
      best: '#7c8da3',
      ink: '#08101a',
      stoneHot: '#ff8a4c'
    };

    // Four stone skins: orange, rust red, grey-brown, and one darker one. Matte
    // bodies with a lit facet; the dark outline is what separates them from the
    // field at 52px.
    var ROCK_SKINS = [
      { body: '#e8722a', shade: '#b8541c', crater: '#7d3410', rim: '#ffb067', hot: '#ff6b2c' },
      { body: '#f0803a', shade: '#c25a1e', crater: '#82380f', rim: '#ffc08a', hot: '#ff6b2c' },
      { body: '#d2601f', shade: '#9e4516', crater: '#6e2c0c', rim: '#ffa95c', hot: '#ff6b2c' },
      { body: '#c9561f', shade: '#933c13', crater: '#63260a', rim: '#ff9d4d', hot: '#ff6b2c' }
    ];

    function mixRGB(a, b, t) {
      return 'rgb(' + Math.round(a[0] + (b[0] - a[0]) * t) + ',' +
                      Math.round(a[1] + (b[1] - a[1]) * t) + ',' +
                      Math.round(a[2] + (b[2] - a[2]) * t) + ')';
    }
    function multColor(m) { return COL.mult; }
    function multT(m) { return clamp((m - 1) / (CFG.MULT_MAX - 1), 0, 1); }

    // ---- layout
    function resize() {
      DPR = Math.min(window.devicePixelRatio || 1, 2);
      W = tuning ? tuning.width : canvas.clientWidth || window.innerWidth;
      H = tuning ? tuning.height : canvas.clientHeight || window.innerHeight;
      canvas.width = Math.round(W * DPR);
      canvas.height = Math.round(H * DPR);
      ctx.setTransform(DPR, 0, 0, DPR, 0, 0);

      PX = previewPx(sizes().orbit) / (2 * CFG.R_OUT);
      CX = W / 2;
      CY = H / 2;
      ARENA = PX * CFG.R_OUT;
      BAND = Math.max(0, CY - ARENA);
      SIDEB = Math.max(0, (W - 2 * ARENA) / 2);
      HUDMODE = BAND >= 62 ? 'band' : (SIDEB >= 74 ? 'side' : 'centre');

      bgGrad = ctx.createRadialGradient(CX, CY, 0, CX, CY, Math.max(W, H) * 0.72);
      bgGrad.addColorStop(0, '#0a0f18');
      bgGrad.addColorStop(0.45, '#05070d');
      bgGrad.addColorStop(1, '#03040a');

      vigGrad = ctx.createRadialGradient(CX, CY, ARENA * 0.62, CX, CY, Math.max(W, H) * 0.8);
      vigGrad.addColorStop(0, 'rgba(0,0,0,0)');
      vigGrad.addColorStop(0.62, 'rgba(0,0,0,0.26)');
      vigGrad.addColorStop(1, 'rgba(0,0,0,0.74)');

      planetKey = -1;
    }

    function planetRadius() { return previewPx(sizes().planet) / 2; }

    function buildPlanet() {
      var R = planetRadius();
      var key = Math.round(R);
      if (key === planetKey && planetGrad) { return; }
      planetKey = key;
      var lx = CX - R * 0.32, ly = CY - R * 0.36;
      planetGrad = ctx.createRadialGradient(lx, ly, R * 0.05, CX + R * 0.10, CY + R * 0.12, R * 1.18);
      planetGrad.addColorStop(0, '#1c4a70');
      planetGrad.addColorStop(0.42, '#12324f');
      planetGrad.addColorStop(0.82, '#0e2942');
      planetGrad.addColorStop(1, '#0a1f33');
      atmoGrad = ctx.createRadialGradient(CX, CY, R * 0.94, CX, CY, R * 1.30);
      atmoGrad.addColorStop(0, 'rgba(90,180,255,0.35)');
      atmoGrad.addColorStop(0.5, 'rgba(90,180,255,0.12)');
      atmoGrad.addColorStop(1, 'rgba(90,180,255,0)');
    }

    // ---- starfield
    function buildStars(rand) {
      rand = rand || Math.random;
      stars.length = 0;
      var i, layer;
      for (i = 0; i < 150; i++) {
        layer = i < 70 ? 0 : (i < 120 ? 1 : 2);
        stars.push({
          a: rand() * TAU,
          rad: 0.10 + Math.pow(rand(), 0.55) * 1.95,
          size: layer === 2 ? 1.5 + rand() * 1.3 : 0.7 + rand() * 1.0,
          alpha: layer === 2 ? 0.28 + rand() * 0.30 : 0.10 + rand() * 0.22,
          layer: layer,
          phase: rand() * TAU,
          tw: 0.4 + rand() * 1.6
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

    // ---- asteroid shape, built once per shard
    function rockOf(sh) {
      if (sh._vis) { return sh._vis; }
      var n = 11, i, k, pts = [], seed = sh.a * 37.13 + sh.ring * 11.7;
      function rnd() {
        seed = (seed * 16807) % 2147483647;
        return seed / 2147483647;
      }
      // visual scale only, never below the hit box
      var vs = 1.70 + rnd() * 0.50;
      // rounded chunky body: shallow variation, no spikes
      for (i = 0; i < n; i++) {
        var phi = (i / n) * TAU + (rnd() - 0.5) * 0.10;
        var j = 0.86 + rnd() * 0.14;
        pts.push({ c: Math.cos(phi) * j, s: Math.sin(phi) * j });
      }
      // painted craters: a dark bowl with a lit rim on one side
      var craters = [], cn = 3 + Math.floor(rnd() * 2);
      for (i = 0; i < cn; i++) {
        craters.push({
          r: (rnd() - 0.5) * 1.0,
          t: (rnd() - 0.5) * 1.0,
          s: 0.16 + rnd() * 0.16
        });
      }
      // flat texture blotches, so the body is not one solid fill
      var blot = [];
      for (i = 0; i < 4; i++) {
        blot.push({ r: (rnd() - 0.5) * 1.2, t: (rnd() - 0.5) * 1.2, s: 0.22 + rnd() * 0.26 });
      }
      sh._vis = {
        pts: pts,
        vs: vs,
        craters: craters,
        blot: blot,
        spin: ((rnd() < 0.5 ? -1 : 1) * (0.5 + rnd() * 0.9)) / vs,
        phase: rnd() * TAU,
        beat: 0.7 + rnd() * 0.9,
        skin: Math.floor(rnd() * ROCK_SKINS.length)
      };
      return sh._vis;
    }

    // ---- effects
    function spawnGraze(sh, s) {
      var ring = sh.ring === 1 ? s.rOut : s.rIn;
      var x = xOf(sh.a, ring), y = yOf(sh.a, ring);
      var i;
      for (i = 0; i < 6; i++) {
        var ang = Math.random() * TAU, spd = 50 + Math.random() * 130;
        sparks.push({
          x: x, y: y,
          vx: Math.cos(ang) * spd, vy: Math.sin(ang) * spd,
          life: 1, size: 1.1 + Math.random() * 1.5
        });
      }
      waves.push({ x: x, y: y, r: 4, to: 24, life: 1, color: 'rgba(255,255,255,0.85)', width: 1.2 });
      // the gap the rock left behind blooms warm for a quarter of a second
      waves.push({ x: x, y: y, r: 5, to: 30, life: 1, rate: 4.2, color: 'rgba(255,143,74,0.95)', width: 3.0 });
      waves.push({ x: x, y: y, r: 3, to: 17, life: 1, rate: 5.0, color: 'rgba(255,176,103,0.85)', width: 1.8 });
      var sx = xOf(s.angle, s.r), sy = yOf(s.angle, s.r);
      streaks.push({ x: sx, y: sy, ang: s.angle + Math.PI / 2, life: 1 });
      hullFlash = 1;
    }

    function spawnPickup(o, s) {
      var ring = o.ring === 1 ? s.rOut : s.rIn;
      var x = xOf(o.a, ring), y = yOf(o.a, ring);
      waves.push({
        x: x, y: y, r: 5, to: o.bait ? 46 : 30, life: 1,
        color: o.bait ? 'rgba(90,224,255,0.95)' : 'rgba(120,240,200,0.85)', width: o.bait ? 2 : 1.2
      });
    }

    // Each tile is a different section cut from the actual cached ship art.
    function shipParts() {
      if (ship.parts) { return ship.parts; }
      var c = ship.canvas, w = c.width, h = c.height;
      var parts = [
        [[.10,.11],[.69,.07],[.70,.32],[.35,.34],[.15,.38]],
        [[.15,.62],[.35,.66],[.70,.68],[.69,.93],[.10,.89]],
        [[.48,.35],[.70,.32],[.78,.43],[.79,.56],[.70,.68],[.48,.63]],
        [[.70,.32],[1,0],[1,1],[.70,.68],[.79,.56],[.78,.43]],
        [[.15,.38],[.35,.34],[.70,.32],[.48,.35],[.48,.63],[.70,.68],[.35,.66],[.15,.62]],
        [[0,0],[.15,.38],[.15,.62],[0,1]]
      ];
      ship.parts = parts.map(function(poly, index) {
        var a=document.createElement('canvas');a.width=w;a.height=h;
        var g=a.getContext('2d'), x=0,y=0;
        g.beginPath();poly.forEach(function(pt,i){x+=pt[0];y+=pt[1];if(i){g.lineTo(pt[0]*w,pt[1]*h);}else{g.moveTo(pt[0]*w,pt[1]*h);}});g.closePath();
        g.save();g.clip();g.drawImage(c,0,0);g.restore();
        g.globalCompositeOperation='source-atop';g.strokeStyle='#1a0e08';g.lineWidth=6*SHIP_SS;g.stroke();
        if(index===5) {
          g.globalCompositeOperation='source-over';
          var u=ship.L*SHIP_SS;
          g.fillStyle='#e8fbff';
          g.beginPath();g.arc(w/2-.905*u,h/2+.110*u,.044*u,0,TAU);g.fill();
          g.beginPath();g.arc(w/2-.905*u,h/2-.110*u,.044*u,0,TAU);g.fill();
        }
        return {image:a,x:(x/poly.length-.5)*ship.uw*ship.L,y:(y/poly.length-.5)*ship.uh*ship.L};
      });
      return ship.parts;
    }

    function spawnDeath(s) {
      var L = shipLength();
      if (!ship || Math.abs(ship.L-L)>.02) { buildShip(L); }
      var x=xOf(s.angle,s.r),y=yOf(s.angle,s.r), angle=lastJetAngle;
      var c=Math.cos(angle), sn=Math.sin(angle), directions=[[-.20,-1.0],[-.28,1.03],[.54,-.66],[1.22,.22],[-.70,.55],[-1.18,-.23]];
      return {x:x,y:y,angle:angle,age:0,size:1.98*L+3,w:ship.uw*L,h:ship.uh*L,
        parts:shipParts().map(function(tile,i) {
          var v=directions[i], rate=L*4.7;
          return {image:tile.image,x:tile.x,y:tile.y,vx:(c*v[0]-sn*v[1])*rate,vy:(sn*v[0]+c*v[1])*rate,spin:[-8,9,6,-5,7,-11][i]};
        })};
    }

    function drawDeath(d) {
      var t=d.age-HIT_STOP;
      if (t<0 || t>=.60) {return;}
      var p, i, c=Math.cos(d.angle), sn=Math.sin(d.angle);
      var drag=(1-Math.exp(-3.6*t))/3.6;
      for(i=0;i<d.parts.length;i++) {
        p=d.parts[i];ctx.save();
        ctx.translate(d.x+c*p.x-sn*p.y+p.vx*drag,d.y+sn*p.x+c*p.y+p.vy*drag);
        ctx.rotate(d.angle+p.spin*t);ctx.globalAlpha=Math.pow(1-t/.60,.58);
        ctx.drawImage(p.image,-d.w/2-p.x,-d.h/2-p.y,d.w,d.h);ctx.restore();
      }
      // A pair of embers per part. Drag and a pull toward the planet.
      for(i=0;i<12;i++) {
        p=d.parts[i%6];var e=t-i*.007;
        if(e<0)continue;
        var d2=(1-Math.exp(-6*e))/6, pull=e*e*.38;
        ctx.globalAlpha=.9*Math.max(0,1-e/.46);
        ctx.fillStyle=i%3===0?'#ffe1a0':(i%3===1?'#ff9b42':'#ef5b28');
        var ex=d.x+c*p.x-sn*p.y+p.vx*d2*(.39+.064*i)+(CX-d.x)*pull;
        var ey=d.y+sn*p.x+c*p.y+p.vy*d2*(.39+.064*i)+(CY-d.y)*pull;
        ctx.fillRect(ex,ey, i%3===0?2.5:1.7, i%3===0?2.5:1.7);
      }
      if(t<.25) {
        var k=t/.25, r=d.size*(.12+1.38*easeOut(k));
        ctx.strokeStyle='#ffb76d';ctx.globalAlpha=.9*(1-k);ctx.lineWidth=3.3*(1-k)+.6;
        ctx.beginPath();ctx.arc(d.x,d.y,r,0,TAU);ctx.stroke();
      }
      if(t<.08) {
        var q=1-t/.08, r2=d.size*(.25+.08*(1-q));
        ctx.globalAlpha=q;ctx.drawImage(burstImage(),d.x-r2,d.y-r2,r2*2,r2*2);
        ctx.globalAlpha=q;ctx.fillStyle='#fff';ctx.beginPath();ctx.arc(d.x,d.y,Math.max(.4,d.size*.07*q),0,TAU);ctx.fill();
      }
      ctx.globalAlpha=1;
    }

    function syncEffects() {
      var s = sim.state();
      if (!s.running && !seenDead) {
        seenDead = true;
        death = spawnDeath(s);
      }
      if (s.running) { seenDead = false; }
      if (s.grazeFx && s.grazeFx !== seenGraze) {
        seenGraze = s.grazeFx;
        spawnGraze(s.grazeFx, s);
        pops.push({ a: s.grazeFx.a - 0.16, r: s.r, text: '+' + Math.round(CFG.GRAZE * s.mult), life: 1 });
        if (pops.length > 6) { pops.shift(); }
      }
      if (s.pickupFx && s.pickupFx !== seenPickup) {
        seenPickup = s.pickupFx;
        spawnPickup(s.pickupFx, s);
      }
    }

    function tickFx(dt) {
      var i, p;
      for (i = sparks.length - 1; i >= 0; i--) {
        p = sparks[i];
        p.x += p.vx * dt;
        p.y += p.vy * dt;
        p.vx *= (1 - 2.6 * dt);
        p.vy *= (1 - 2.6 * dt);
        p.life -= dt * 1.9;
        if (p.life <= 0) { sparks.splice(i, 1); }
      }
      for (i = waves.length - 1; i >= 0; i--) {
        p = waves[i];
        p.life -= dt * (p.rate || 1.8);
        p.r += (p.to - p.r) * Math.min(1, dt * 9);
        if (p.life <= 0) { waves.splice(i, 1); }
      }
      for (i = streaks.length - 1; i >= 0; i--) {
        streaks[i].life -= dt * 3.2;
        if (streaks[i].life <= 0) { streaks.splice(i, 1); }
      }
      for (i = pops.length - 1; i >= 0; i--) {
        pops[i].life -= dt * 1.5;
        if (pops[i].life <= 0) { pops.splice(i, 1); }
      }
      var st2 = sim.state();
      if (st2.flipping && !wasFlipping) { chroma = 1; }
      wasFlipping = st2.flipping;
      if (chroma > 0) { chroma = Math.max(0, chroma - dt * 1.7); }
      if (hullFlash > 0) { hullFlash = Math.max(0, hullFlash - dt * 3.4); }
    }

    // ---- pieces
    function drawStars(s) {
      var i, p, a, x, y;
      for (i = 0; i < stars.length; i++) {
        p = stars[i];
        a = p.a - s.angle * (0.018 + p.layer * 0.030);
        x = CX + Math.cos(a) * p.rad * PX;
        y = CY + Math.sin(a) * p.rad * PX;
        if (x < -4 || x > W + 4 || y < -4 || y > H + 4) { continue; }
        ctx.globalAlpha = p.alpha * (0.72 + 0.28 * Math.sin(clock * p.tw + p.phase));
        ctx.fillStyle = p.layer === 2 ? 'rgba(255,255,255,0.85)' : 'rgba(226,236,248,0.55)';
        ctx.fillRect(x, y, p.size, p.size);
      }
      ctx.globalAlpha = 1;
    }

    function drawPlanet(s) {
      buildPlanet();
      var R = planetRadius(), k;
      ctx.globalAlpha = 1;
      ctx.fillStyle = atmoGrad;
      ctx.beginPath();
      ctx.arc(CX, CY, R * 1.30, 0, TAU);
      ctx.fill();

      ctx.fillStyle = planetGrad;
      ctx.beginPath();
      ctx.arc(CX, CY, R, 0, TAU);
      ctx.fill();

      // surface: banding, craters, limb light. It is the largest object on
      // screen, so it carries painted detail like everything else.
      ctx.save();
      ctx.beginPath();
      ctx.arc(CX, CY, R, 0, TAU);
      ctx.clip();

      // horizontal banding
      for (k = 0; k < 4; k++) {
        ctx.globalAlpha = (k % 2 ? 0.13 : 0.09);
        ctx.fillStyle = k % 2 ? '#2a6e9b' : '#0d2942';
        ctx.beginPath();
        ctx.ellipse(CX, CY - R * 0.62 + k * R * 0.40, R * 1.05, R * (0.10 + 0.03 * k), 0, 0, TAU);
        ctx.fill();
      }

      // craters
      for (k = 0; k < 4; k++) {
        var pcx = CX + Math.cos(1.1 + k * 1.9) * R * 0.46;
        var pcy = CY + Math.sin(1.1 + k * 1.9) * R * 0.44;
        var pr2 = R * (0.11 + 0.05 * (k % 3));
        ctx.globalAlpha = 0.30;
        ctx.fillStyle = '#0a2338';
        ctx.beginPath();
        ctx.arc(pcx, pcy, pr2, 0, TAU);
        ctx.fill();
        ctx.globalAlpha = 0.35;
        ctx.strokeStyle = '#3e8fbf';
        ctx.lineWidth = Math.max(1, R * 0.022);
        ctx.beginPath();
        ctx.arc(pcx, pcy, pr2, Math.PI * 0.85, Math.PI * 1.9);
        ctx.stroke();
      }
      ctx.globalAlpha = 1;
      ctx.restore();

      // a soft cloud band across the lit side
      ctx.save();
      ctx.beginPath();
      ctx.arc(CX, CY, R, 0, TAU);
      ctx.clip();
      ctx.globalAlpha = 0.07;
      ctx.strokeStyle = 'rgba(62,143,191,0.95)';
      ctx.lineWidth = R * 0.20;
      ctx.beginPath();
      ctx.arc(CX, CY - R * 0.30, R * 0.98, 0.30, Math.PI - 0.35);
      ctx.stroke();
      ctx.globalAlpha = 0.05;
      ctx.lineWidth = R * 0.13;
      ctx.beginPath();
      ctx.arc(CX, CY + R * 0.34, R * 0.95, 0.35, Math.PI - 0.5);
      ctx.stroke();
      ctx.restore();

      // aurora along the limb: slow, cool, low alpha. It must not compete.
      var aPhase = clock * 0.22;
      for (k = 0; k < 2; k++) {
        ctx.globalAlpha = (k === 0 ? 0.10 : 0.06) * (0.55 + 0.45 * Math.sin(aPhase + k * 2.1));
        ctx.strokeStyle = k === 0 ? '#5ab4ff' : '#8f7bff';
        ctx.lineWidth = R * (k === 0 ? 0.10 : 0.16);
        ctx.beginPath();
        ctx.arc(CX, CY, R * (1.02 + 0.05 * k), aPhase + k * 1.9, aPhase + k * 1.9 + 2.1);
        ctx.stroke();
      }
      ctx.globalAlpha = 1;

      // limb light on the lit side, then the heavy outline every object shares
      ctx.globalAlpha = 0.8;
      ctx.strokeStyle = 'rgba(120,200,255,0.95)';
      ctx.lineWidth = Math.max(2.2, R * 0.075);
      ctx.beginPath();
      ctx.arc(CX, CY, R * 0.99, Math.PI * 0.05, Math.PI * 0.95);
      ctx.stroke();
      ctx.globalAlpha = 1;
      ctx.strokeStyle = '#0a1622';
      ctx.lineWidth = inkWidth(3);
      ctx.beginPath();
      ctx.arc(CX, CY, R, 0, TAU);
      ctx.stroke();
    }

    // One cached bloom sprite, built once, drawn scaled. Never a gradient per
    // frame per particle.
    function burstImage() {
      if (burstSprite) { return burstSprite; }
      var n = 128;
      var cv = document.createElement('canvas');
      cv.width = n; cv.height = n;
      var g = cv.getContext('2d');
      var rg = g.createRadialGradient(n / 2, n / 2, 0, n / 2, n / 2, n / 2);
      rg.addColorStop(0, 'rgba(255,255,255,0.95)');
      rg.addColorStop(0.18, 'rgba(190,150,255,0.80)');
      rg.addColorStop(0.42, 'rgba(120,110,255,0.45)');
      rg.addColorStop(0.70, 'rgba(90,180,255,0.16)');
      rg.addColorStop(1, 'rgba(90,180,255,0)');
      g.fillStyle = rg;
      g.fillRect(0, 0, n, n);
      burstSprite = cv;
      return cv;
    }

    function heatOf(st) {
      return diffAt(st.score);
    }

    function drawLane(r, hot, heat, phase) {
      var pr = r * PX;
      ctx.setLineDash([]);
      ctx.globalAlpha = hot ? 0.30 : 0.16;
      ctx.strokeStyle = hot ? COL.laneHot : COL.lane;
      ctx.lineWidth = 7;
      ctx.beginPath();
      ctx.arc(CX, CY, pr, 0, TAU);
      ctx.stroke();

      ctx.setLineDash([2, 8 - 3.2 * heat]);
      ctx.globalAlpha = hot ? 1 : 0.55;
      ctx.strokeStyle = hot ? COL.laneHot : COL.lane;
      ctx.lineWidth = 1.3;
      ctx.beginPath();
      ctx.arc(CX, CY, pr, phase % TAU, phase % TAU + TAU);
      ctx.stroke();
      ctx.setLineDash([]);
      ctx.globalAlpha = 1;
    }

    function drawRock(sh, s) {
      var sr = sh.ring === 1 ? s.rOut : s.rIn;
      var edge = sh.a - s.angle;
      var fade = clamp(Math.min(edge + CFG.DESPAWN + 0.1, CFG.LOOKAHEAD - edge + 0.4), 0, 1);
      if (fade <= 0) { return; }
      var v = rockOf(sh);
      var skin = ROCK_SKINS[v.skin];
      var ca = Math.cos(sh.a), sa = Math.sin(sh.a);
      var cx = CX + ca * sr * PX, cy = CY + sa * sr * PX;
      var rPx = sh.h;
      var tPx = sh.w * (sh.ring ? CFG.R_OUT : CFG.R_IN);
      var d = previewPx(lerp(sizes().rockMin,sizes().rockMax,(v.vs-1.70)/.50));
      var factor = Math.max(1,d-inkWidth(3)) / (2 * Math.max(rPx,tPx));
      rPx *= factor; tPx *= factor;
      var rot = v.phase + v.spin * clock;
      var cr = Math.cos(rot), srn = Math.sin(rot);
      var i, p, R, T, x, y;
      var ring = sr * PX;
      var pulse = 0.6 + 0.4 * Math.sin(clock * 1.3 * v.beat + v.phase);

      // short motion trail, and a warm bloom: warm is the danger cue
      ctx.globalAlpha = 0.13 * fade * (0.6 + 0.4 * pulse);
      ctx.strokeStyle = skin.hot;
      ctx.lineWidth = Math.max(1.4, rPx * 1.0);
      ctx.beginPath();
      ctx.arc(CX, CY, ring, sh.a + 0.030, sh.a + 0.110);
      ctx.stroke();

      var bloom = ctx.createRadialGradient(cx, cy, rPx * 0.6, cx, cy, Math.max(rPx, tPx) * 1.7);
      bloom.addColorStop(0, 'rgba(255,107,44,' + (0.14 * fade * (0.7 + 0.3 * pulse)) + ')');
      bloom.addColorStop(0.6, 'rgba(255,107,44,' + (0.05 * fade) + ')');
      bloom.addColorStop(1, 'rgba(255,107,44,0)');
      ctx.globalAlpha = 1;
      ctx.fillStyle = bloom;
      ctx.beginPath();
      ctx.arc(cx, cy, Math.max(rPx, tPx) * 1.7, 0, TAU);
      ctx.fill();

      // body
      ctx.globalAlpha = fade;
      ctx.fillStyle = skin.body;
      ctx.beginPath();
      for (i = 0; i < v.pts.length; i++) {
        p = v.pts[i];
        R = p.c * rPx;
        T = p.s * tPx;
        x = cx + ca * (R * cr - T * srn) - sa * (R * srn + T * cr);
        y = cy + sa * (R * cr - T * srn) + ca * (R * srn + T * cr);
        if (i === 0) { ctx.moveTo(x, y); } else { ctx.lineTo(x, y); }
      }
      ctx.closePath();
      ctx.fill();

      g_save: {
        ctx.save();
        ctx.clip();
        // painted texture blotches
        ctx.fillStyle = skin.shade;
        ctx.globalAlpha = 0.42 * fade;
        for (i = 0; i < v.blot.length; i++) {
          p = v.blot[i];
          R = p.r * rPx;
          T = p.t * tPx;
          x = cx + ca * (R * cr - T * srn) - sa * (R * srn + T * cr);
          y = cy + sa * (R * cr - T * srn) + ca * (R * srn + T * cr);
          ctx.beginPath();
          ctx.ellipse(x, y, Math.max(1.2, p.s * rPx), Math.max(1, p.s * tPx * 0.8), rot, 0, TAU);
          ctx.fill();
        }
        // craters: dark bowl, lit rim on the upper side
        for (i = 0; i < v.craters.length; i++) {
          p = v.craters[i];
          R = p.r * rPx;
          T = p.t * tPx;
          x = cx + ca * (R * cr - T * srn) - sa * (R * srn + T * cr);
          y = cy + sa * (R * cr - T * srn) + ca * (R * srn + T * cr);
          var rr2 = Math.max(1.4, p.s * Math.min(rPx, tPx));
          ctx.globalAlpha = 0.95 * fade;
          ctx.fillStyle = skin.crater;
          ctx.beginPath();
          ctx.ellipse(x, y, rr2, rr2 * 0.82, rot, 0, TAU);
          ctx.fill();
          ctx.globalAlpha = 0.8 * fade;
          ctx.strokeStyle = skin.rim;
          ctx.lineWidth = 1.1;
          ctx.beginPath();
          ctx.ellipse(x, y, rr2, rr2 * 0.82, rot, Math.PI * 0.95, Math.PI * 1.95);
          ctx.stroke();
        }
        ctx.restore();
      }

      // one heavy outline, 3px at display size, same as the ship
      ctx.globalAlpha = fade;
      ctx.strokeStyle = '#1a0e08';
      ctx.lineWidth = inkWidth(3);
      ctx.beginPath();
      for (i = 0; i < v.pts.length; i++) {
        p = v.pts[i];
        R = p.c * rPx;
        T = p.s * tPx;
        x = cx + ca * (R * cr - T * srn) - sa * (R * srn + T * cr);
        y = cy + sa * (R * cr - T * srn) + ca * (R * srn + T * cr);
        if (i === 0) { ctx.moveTo(x, y); } else { ctx.lineTo(x, y); }
      }
      ctx.closePath();
      ctx.stroke();
      ctx.globalAlpha = 1;
    }

    // One in three shards is a satellite. Visual only: same hit box, same gaps,
    // same audit. The family is picked from the shard's own angle, so the sim
    // RNG stream is untouched.
    function isSat(sh) {
      var h = Math.abs(Math.sin(sh.a * 12.9898 + sh.ring * 78.233) * 43758.5453) % 1;
      return h < 0.34;
    }

    function drawShard(sh, s) {
      if (isSat(sh)) { drawSat(sh, s); } else { drawRock(sh, s); }
    }

    // Angular metal hull, two panels on booms, a dish, a slow drift and a red
    // beacon blinking out of phase. Cool body is fine: the beacon is the cue.
    function drawSat(sh, s) {
      var sr = sh.ring === 1 ? s.rOut : s.rIn;
      var edge = sh.a - s.angle;
      var fade = clamp(Math.min(edge + CFG.DESPAWN + 0.1, CFG.LOOKAHEAD - edge + 0.4), 0, 1);
      if (fade <= 0) { return; }
      var v = rockOf(sh);
      var ca = Math.cos(sh.a), sa = Math.sin(sh.a);
      var bob = Math.sin(clock * 0.8 + v.phase) * 1.6;
      var ringPx = sr * PX + bob;
      var cx = CX + ca * ringPx, cy = CY + sa * ringPx;
      var u = Math.max(2, (previewPx(sizes().satellite) - inkWidth(2.4)) / 2.48);
      var rot = v.phase + clock * 0.20;
      var cr = Math.cos(rot), srn = Math.sin(rot);
      var i, RR, TT, side, quad, p, ang;

      function P(rr, tt) {
        RR = rr * cr - tt * srn;
        TT = rr * srn + tt * cr;
        return [cx + ca * RR - sa * TT, cy + sa * RR + ca * TT];
      }

      ctx.globalAlpha = fade;

      // booms
      ctx.strokeStyle = '#5a6e85';
      ctx.lineWidth = Math.max(1, u * 0.10);
      ctx.beginPath();
      var q1 = P(0, 0.34 * u), q2 = P(0, 1.06 * u);
      ctx.moveTo(q1[0], q1[1]); ctx.lineTo(q2[0], q2[1]);
      var q3 = P(0, -0.34 * u), q4 = P(0, -1.06 * u);
      ctx.moveTo(q3[0], q3[1]); ctx.lineTo(q4[0], q4[1]);
      ctx.stroke();

      // solar panels
      for (side = -1; side <= 1; side += 2) {
        quad = [P(0.44 * u, side * 0.60 * u), P(0.44 * u, side * 1.24 * u),
                P(-0.44 * u, side * 1.24 * u), P(-0.44 * u, side * 0.60 * u)];
        ctx.beginPath();
        ctx.moveTo(quad[0][0], quad[0][1]);
        for (i = 1; i < 4; i++) { ctx.lineTo(quad[i][0], quad[i][1]); }
        ctx.closePath();
        ctx.fillStyle = '#24507a';
        ctx.fill();
        ctx.strokeStyle = '#0a1119';
        ctx.lineWidth = inkWidth(2.4);
        ctx.stroke();
        ctx.globalAlpha = 0.75 * fade;
        ctx.strokeStyle = '#6fa8d8';
        ctx.lineWidth = 0.9;
        ctx.beginPath();
        var m2 = P(0.44 * u, side * 0.92 * u), m3 = P(-0.44 * u, side * 0.92 * u);
        ctx.moveTo(m2[0], m2[1]);
        ctx.lineTo(m3[0], m3[1]);
        ctx.stroke();
        ctx.globalAlpha = fade;
      }

      // hull: angular metal, six sides, cool grey-blue
      ctx.beginPath();
      for (i = 0; i < 6; i++) {
        ang = (i / 6) * TAU + 0.26;
        p = P(Math.sin(ang) * 0.44 * u, Math.cos(ang) * 0.62 * u);
        if (i === 0) { ctx.moveTo(p[0], p[1]); } else { ctx.lineTo(p[0], p[1]); }
      }
      ctx.closePath();
      ctx.fillStyle = '#8fa6bf';
      ctx.fill();
      ctx.strokeStyle = '#0a1119';
      ctx.lineWidth = inkWidth(3);
      ctx.stroke();

      // red rim light just inside the outline: the hull itself says danger,
      // so the satellite still reads when the beacon is between blinks
      ctx.beginPath();
      for (i = 0; i < 6; i++) {
        ang = (i / 6) * TAU + 0.26;
        p = P(Math.sin(ang) * 0.44 * u * 0.80, Math.cos(ang) * 0.62 * u * 0.80);
        if (i === 0) { ctx.moveTo(p[0], p[1]); } else { ctx.lineTo(p[0], p[1]); }
      }
      ctx.closePath();
      ctx.strokeStyle = 'rgba(255,59,59,0.62)';
      ctx.lineWidth = 1.3;
      ctx.stroke();
      ctx.globalAlpha = 0.45 * fade;
      ctx.strokeStyle = '#c8d8ea';
      ctx.lineWidth = 0.9;
      ctx.beginPath();
      var h1 = P(-0.18 * u, -0.42 * u), h2 = P(-0.18 * u, 0.42 * u);
      ctx.moveTo(h1[0], h1[1]); ctx.lineTo(h2[0], h2[1]);
      ctx.stroke();
      ctx.globalAlpha = fade;

      // dish on the leading face
      var d0 = P(-0.30 * u, -0.30 * u), d1 = P(-0.62 * u, -0.52 * u), d2 = P(-0.10 * u, -0.56 * u);
      ctx.beginPath();
      ctx.moveTo(d0[0], d0[1]); ctx.lineTo(d1[0], d1[1]); ctx.lineTo(d2[0], d2[1]);
      ctx.closePath();
      ctx.fillStyle = '#b8c8d8';
      ctx.fill();
      ctx.strokeStyle = '#0a1119';
      ctx.lineWidth = 1;
      ctx.stroke();

      // red beacon: the one warm thing on it, blinking out of phase
      var blink = 0.62 + 0.38 * Math.sin(clock * 3.1 + v.phase * 2.7);
      var b = P(0.26 * u, 0.30 * u);
      ctx.globalAlpha = (0.25 + 0.75 * blink) * fade;
      var bg = ctx.createRadialGradient(b[0], b[1], 0, b[0], b[1], Math.max(6, u * 1.25));
      bg.addColorStop(0, 'rgba(255,45,45,0.55)');
      bg.addColorStop(0.45, 'rgba(255,45,45,0.18)');
      bg.addColorStop(1, 'rgba(255,45,45,0)');
      ctx.fillStyle = bg;
      ctx.beginPath();
      ctx.arc(b[0], b[1], Math.max(6, u * 1.25), 0, TAU);
      ctx.fill();
      ctx.globalAlpha = (0.6 + 0.4 * blink) * fade;
      ctx.fillStyle = '#ff3b3b';
      ctx.beginPath();
      ctx.arc(b[0], b[1], Math.max(1.6, u * 0.22), 0, TAU);
      ctx.fill();
      ctx.globalAlpha = 1;
    }

    function drawCell(o, s) {
      var orr = o.ring === 1 ? s.rOut : s.rIn;
      var x = xOf(o.a, orr), y = yOf(o.a, orr);
      var pulse = 1 + 0.14 * Math.sin(clock * 4.2 + o.a * 3);
      var r = previewPx(sizes().cell) * (o.bait ? 1 : 1.02 / 1.34) * pulse / 4;

      // the glow is the tell: if it blooms, you can take it
      var glowA = 0.34 + 0.16 * Math.sin(clock * 4.2 + o.a * 3);
      var halo = ctx.createRadialGradient(x, y, r * 0.3, x, y, r * 2.0);
      halo.addColorStop(0, 'rgba(90,224,255,' + (o.bait ? 0.46 : 0.34) + ')');
      halo.addColorStop(0.35, 'rgba(90,224,255,' + (o.bait ? 0.20 : 0.14) + ')');
      halo.addColorStop(0.72, 'rgba(74,222,128,' + glowA * 0.12 + ')');
      halo.addColorStop(1, 'rgba(74,222,128,0)');
      ctx.globalAlpha = 1;
      ctx.fillStyle = halo;
      ctx.beginPath();
      ctx.arc(x, y, r * 2.0, 0, TAU);
      ctx.fill();

      if (o.bait) {
        ctx.save();
        ctx.translate(x, y);
        ctx.rotate(clock * 0.8);
        ctx.globalAlpha = 0.9;
        ctx.strokeStyle = '#5ae0ff';
        ctx.lineWidth = 1;
        ctx.setLineDash([3, 4]);
        ctx.beginPath();
        ctx.arc(0, 0, r * 1.7, 0, TAU);
        ctx.stroke();
        ctx.setLineDash([]);
        ctx.restore();
      }

      ctx.save();
      ctx.translate(x, y);
      ctx.rotate(Math.PI / 4 + clock * 0.5);
      ctx.globalAlpha = 1;
      ctx.fillStyle = '#5ae0ff';
      ctx.beginPath();
      ctx.rect(-r * 0.62, -r * 0.62, r * 1.24, r * 1.24);
      ctx.fill();
      ctx.globalAlpha = 1;
      ctx.strokeStyle = '#0a1a14';
      ctx.lineWidth = inkWidth(2);
      ctx.stroke();
      ctx.strokeStyle = '#4ade80';
      ctx.lineWidth = 1.2;
      ctx.stroke();
      ctx.restore();

      ctx.globalAlpha = 0.95;
      ctx.fillStyle = '#ffffff';
      ctx.beginPath();
      ctx.arc(x, y, r * 0.30, 0, TAU);
      ctx.fill();
      ctx.globalAlpha = 1;
    }

    // ---- ship: drawn once at 6x display size into an offscreen canvas, then
    // scaled down when drawn, so the silhouette is antialiased instead of ragged.
    var ship = null;
    var plumeLen = 0.60;
    var SHIP_UW = 2.16, SHIP_UH = 1.56, SHIP_SS = 6;

    // Chunky cartoon jet: fat fuselage, rounded nose, big canopy, thick swept
    // wings, tail fins. One closed path so the outline follows it exactly.
    function hullPath(g) {
      g.beginPath();
      g.moveTo(0.98, 0);
      g.quadraticCurveTo(0.98, 0.17, 0.84, 0.22);
      g.lineTo(0.58, 0.27);
      g.lineTo(0.38, 0.35);
      g.lineTo(0.06, 0.58);
      g.lineTo(-0.26, 0.62);
      g.lineTo(-0.34, 0.40);
      g.lineTo(-0.58, 0.33);
      g.lineTo(-0.80, 0.31);
      g.lineTo(-0.94, 0.20);
      g.quadraticCurveTo(-1.00, 0.10, -1.00, 0);
      g.quadraticCurveTo(-1.00, -0.10, -0.94, -0.20);
      g.lineTo(-0.80, -0.31);
      g.lineTo(-0.58, -0.33);
      g.lineTo(-0.34, -0.40);
      g.lineTo(-0.26, -0.62);
      g.lineTo(0.06, -0.58);
      g.lineTo(0.38, -0.35);
      g.lineTo(0.58, -0.27);
      g.lineTo(0.84, -0.22);
      g.quadraticCurveTo(0.98, -0.17, 0.98, 0);
      g.closePath();
    }

    function buildShip(displayL) {
      var cw = Math.max(24, Math.ceil(SHIP_UW * displayL * SHIP_SS));
      var ch = Math.max(24, Math.ceil(SHIP_UH * displayL * SHIP_SS));
      var cv = document.createElement('canvas');
      cv.width = cw;
      cv.height = ch;
      var g = cv.getContext('2d');
      g.translate(cw / 2, ch / 2);
      var u = displayL * SHIP_SS;
      g.scale(u, u);
      g.lineJoin = 'round';
      g.lineCap = 'round';

      // flat saturated cartoon fills: bright yellow body, cream top light,
      // deep amber underside. No gradients on the body itself.
      hullPath(g);
      g.fillStyle = '#ffc93c';
      g.fill();

      g.save();
      hullPath(g);
      g.clip();

      // underside band, flat
      g.fillStyle = '#e2951b';
      g.beginPath();
      g.rect(-1.2, 0.12, 2.4, 0.7);
      g.fill();

      // cream spine
      g.fillStyle = '#ffeaa0';
      g.beginPath();
      g.moveTo(0.92, 0);
      g.lineTo(0.52, 0.12);
      g.lineTo(-0.30, 0.14);
      g.lineTo(-0.30, -0.14);
      g.lineTo(0.52, -0.12);
      g.closePath();
      g.fill();

      // wing panels: a flat darker yellow so the wings read as separate planes
      g.fillStyle = '#f2a91f';
      g.beginPath();
      g.moveTo(0.02, 0.56); g.lineTo(-0.26, 0.62); g.lineTo(-0.33, 0.40); g.lineTo(0.06, 0.34);
      g.closePath(); g.fill();
      g.beginPath();
      g.moveTo(0.02, -0.56); g.lineTo(-0.26, -0.62); g.lineTo(-0.33, -0.40); g.lineTo(0.06, -0.34);
      g.closePath(); g.fill();

      // panel lines, thin and few
      g.globalAlpha = 0.55;
      g.strokeStyle = '#8a5a06';
      g.lineWidth = 0.030;
      g.beginPath(); g.moveTo(0.34, 0.26); g.lineTo(-0.52, 0.30); g.stroke();
      g.beginPath(); g.moveTo(0.34, -0.26); g.lineTo(-0.52, -0.30); g.stroke();
      g.globalAlpha = 1;

      // engine block at the tail
      g.fillStyle = '#3a2a10';
      g.beginPath();
      g.moveTo(-0.66, 0.20); g.lineTo(-0.98, 0.24); g.lineTo(-0.98, -0.24); g.lineTo(-0.66, -0.20);
      g.closePath(); g.fill();
      g.restore();

      // canopy: big, glazed, dark-framed. This is what makes it read as a character.
      g.globalAlpha = 1;
      g.save();
      g.translate(0.34, 0);
      g.beginPath();
      g.ellipse(0, 0, 0.30, 0.19, 0, 0, TAU);
      g.fillStyle = '#56c8ff';
      g.fill();
      g.strokeStyle = '#1a0e08';
      g.lineWidth = 0.055;
      g.stroke();
      g.globalAlpha = 0.95;
      g.fillStyle = '#ffffff';
      g.beginPath();
      g.ellipse(0.09, -0.055, 0.10, 0.042, -0.35, 0, TAU);
      g.fill();
      g.restore();

      // one heavy outline, 3px at display size, whatever the display size is
      g.globalAlpha = 1;
      hullPath(g);
      g.strokeStyle = '#1a0e08';
      g.lineWidth = inkWidth(3) / displayL;
      g.stroke();

      ship = { canvas: cv, L: displayL, uw: SHIP_UW, uh: SHIP_UH };
      return ship;
    }

    function drawShip(s, angle, rad) {
      var L = shipLength();
      if (!ship || Math.abs(ship.L - L) > 0.02) { buildShip(L); }

      var x = xOf(angle, rad), y = yOf(angle, rad);
      var head = angle + Math.PI / 2;

      // bank: nose held slightly into the turn, and pitched into a lane change
      var bank = 0.10;
      var targetR = s.ring === 1 ? s.rOut : s.rIn;
      if (s.flipping) {
        var prog = 1 - clamp(Math.abs(s.r - targetR) / Math.max(0.0001, s.rOut - s.rIn), 0, 1);
        bank += (targetR < s.r ? 1 : -1) * 0.30 * Math.sin(Math.PI * prog);
      }

      // exhaust lengthens with orbital speed, collapses while the ship changes lane
      var speedN = clamp((s.omega - CFG.OMEGA_MIN) / (CFG.OMEGA_MAX - CFG.OMEGA_MIN), 0, 1);
      var wantLen = (0.40 + 0.55 * speedN) * (s.flipping ? 0.40 : 1);
      plumeLen += (wantLen - plumeLen) * 0.25;

      ctx.save();
      ctx.translate(x, y);
      lastJetAngle = head + bank;
      ctx.rotate(lastJetAngle);
      ctx.scale(L, L);

      var i, ny, flick, len;

      // engine haze: a soft gradient, never a flat disc behind the hull
      var hazeR = 0.40 + plumeLen * 0.60;
      var haze = ctx.createRadialGradient(-1.02, 0, 0, -1.02, 0, hazeR);
      haze.addColorStop(0, 'rgba(127,227,255,' + (0.16 + 0.10 * speedN) + ')');
      haze.addColorStop(0.5, 'rgba(127,227,255,' + (0.05 + 0.04 * speedN) + ')');
      haze.addColorStop(1, 'rgba(127,227,255,0)');
      ctx.globalAlpha = 1;
      ctx.fillStyle = haze;
      ctx.beginPath();
      ctx.arc(-1.02, 0, hazeR, 0, TAU);
      ctx.fill();

      for (i = 0; i < 2; i++) {
        ny = i === 0 ? 0.110 : -0.110;
        flick = 0.85 + 0.15 * Math.sin(clock * 41 + i * 1.9);
        len = plumeLen * flick;
        ctx.globalAlpha = 0.32;
        ctx.fillStyle = '#7fe3ff';
        ctx.beginPath();
        ctx.moveTo(-0.92, ny + 0.082);
        ctx.lineTo(-0.92 - len, ny);
        ctx.lineTo(-0.92, ny - 0.082);
        ctx.closePath();
        ctx.fill();
        ctx.globalAlpha = 0.75;
        ctx.fillStyle = '#ffffff';
        ctx.beginPath();
        ctx.moveTo(-0.92, ny + 0.038);
        ctx.lineTo(-0.92 - len * 0.45, ny);
        ctx.lineTo(-0.92, ny - 0.038);
        ctx.closePath();
        ctx.fill();
      }

      ctx.globalAlpha = 1;
      ctx.drawImage(ship.canvas, -ship.uw / 2, -ship.uh / 2, ship.uw, ship.uh);

      // hot nozzle cores sit on top of the bells
      for (i = 0; i < 2; i++) {
        ny = i === 0 ? 0.110 : -0.110;
        ctx.globalAlpha = 0.9;
        ctx.fillStyle = '#e8fbff';
        ctx.beginPath();
        ctx.arc(-0.905, ny, 0.040, 0, TAU);
        ctx.fill();
      }

      // running lights, alternating slowly
      var blink = 0.5 + 0.5 * Math.sin(clock * 2.1);
      ctx.globalAlpha = 0.30 + 0.70 * blink;
      ctx.fillStyle = '#ffffff';
      ctx.beginPath();
      ctx.arc(-0.16, 0.585, 0.048, 0, TAU);
      ctx.fill();
      ctx.globalAlpha = 0.30 + 0.70 * (1 - blink);
      ctx.fillStyle = '#7fe3ff';
      ctx.beginPath();
      ctx.arc(-0.16, -0.585, 0.048, 0, TAU);
      ctx.fill();

      if (hullFlash > 0) {
        ctx.globalAlpha = hullFlash * 0.42;
        ctx.fillStyle = '#ffffff';
        ctx.beginPath();
        ctx.arc(0, 0, 1.15, 0, TAU);
        ctx.fill();
      }

      ctx.globalAlpha = 1;
      ctx.restore();
    }

    // ---- draw
    function render(alpha) {
      var s = sim.state();
      var pa = sim.prevAngle();
      var pr = sim.prevR();
      var angle = pa + (s.angle - pa) * alpha;
      var rad = pr + (s.r - pr) * alpha;
      var i, p, t, k;

      ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
      ctx.fillStyle = COL.field;
      ctx.fillRect(0, 0, W, H);
      ctx.fillStyle = bgGrad;
      ctx.fillRect(0, 0, W, H);

      drawStars(s);
      ctx.fillStyle = vigGrad;
      ctx.fillRect(0, 0, W, H);

      ctx.save();
      if (death && death.age >= HIT_STOP && death.age < HIT_STOP + .20) {
        var shakeT=death.age-HIT_STOP, amp=6*Math.pow(1-shakeT/.20,2);
        ctx.translate(Math.cos(shakeT*150)*amp,Math.sin(shakeT*131)*amp*.66);
      }

      drawPlanet(s);

      // orbital lanes. The dashes tighten and the rock tone warms as the field
      // gets harder: the only cue that the run has stepped up, and it says
      // nothing out loud.
      var heat = heatOf(s);
      drawLane(s.rIn, s.ring === 0 && s.running, heat, s.lanePhase[0]);
      drawLane(s.rOut, s.ring === 1 && s.running, heat, s.lanePhase[1]);

      // asteroids
      for (i = 0; i < s.shards.length; i++) { drawShard(s.shards[i], s); }

      // energy cells
      for (i = 0; i < s.orbs.length; i++) { drawCell(s.orbs[i], s); }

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

      // exhaust: a chromatic trail, cool blue through violet, that separates
      // into bands while the ship is crossing lanes and settles afterwards
      trail.push([angle, rad]);
      if (trail.length > 13) { trail.shift(); }
      var live = s.running ? 1 : 0.25;
      var sep = 0.7 + chroma * 3.6;
      for (i = 1; i < trail.length; i++) {
        t = i / trail.length;
        ctx.globalAlpha = 0.26 * t * t * live;
        ctx.strokeStyle = '#7fe3ff';
        ctx.lineWidth = 0.6 + 2.2 * t;
        ctx.beginPath();
        ctx.moveTo(xOf(trail[i - 1][0], trail[i - 1][1]), yOf(trail[i - 1][0], trail[i - 1][1]));
        ctx.lineTo(xOf(trail[i][0], trail[i][1]), yOf(trail[i][0], trail[i][1]));
        ctx.stroke();
      }
      var CHROMA = ['#5ab4ff', '#7a6bff', '#b06bff'];
      for (k = 0; k < 3; k++) {
        var off = (k - 1) * sep;
        ctx.globalAlpha = (0.20 + 0.16 * chroma) * live;
        ctx.strokeStyle = CHROMA[k];
        ctx.lineWidth = 1.5 + 0.9 * chroma;
        ctx.beginPath();
        for (i = 1; i < trail.length; i++) {
          var ax = xOf(trail[i - 1][0], trail[i - 1][1]), ay = yOf(trail[i - 1][0], trail[i - 1][1]);
          var bx = xOf(trail[i][0], trail[i][1]), by = yOf(trail[i][0], trail[i][1]);
          var dx = bx - ax, dy = by - ay, dl = Math.sqrt(dx * dx + dy * dy) || 1;
          var nx = -dy / dl * off, ny = dx / dl * off;
          if (i === 1) { ctx.moveTo(ax + nx, ay + ny); }
          ctx.lineTo(bx + nx, by + ny);
        }
        ctx.stroke();
      }

      // near-miss streaks past the hull
      for (i = 0; i < streaks.length; i++) {
        p = streaks[i];
        var life = clamp(p.life, 0, 1);
        var len = PX * 0.13 * (1.2 - life * 0.4);
        var dx = Math.cos(p.ang), dy = Math.sin(p.ang);
        ctx.globalAlpha = life * 0.75;
        ctx.strokeStyle = 'rgba(255,255,255,0.92)';
        ctx.lineWidth = 1.6 * life + 0.4;
        ctx.beginPath();
        ctx.moveTo(p.x - dx * len, p.y - dy * len);
        ctx.lineTo(p.x + dx * len * 0.35, p.y + dy * len * 0.35);
        ctx.stroke();
      }

      // flip streak
      if (s.running && s.flipping) {
        var targetR = s.ring === 1 ? s.rOut : s.rIn;
        var frac = clamp(Math.abs(s.r - targetR) / Math.max(0.001, s.rOut - s.rIn), 0, 1);
        var px2 = xOf(angle, rad), py2 = yOf(angle, rad);
        var tx = xOf(angle, targetR), ty = yOf(angle, targetR);
        ctx.globalAlpha = 0.16 * frac;
        ctx.strokeStyle = '#7fe3ff';
        ctx.lineWidth = 6;
        ctx.beginPath();
        ctx.moveTo(px2, py2);
        ctx.lineTo(tx, ty);
        ctx.stroke();
        ctx.globalAlpha = 0.7 * frac;
        ctx.strokeStyle = '#ffffff';
        ctx.lineWidth = 1.4;
        ctx.beginPath();
        ctx.moveTo(px2, py2);
        ctx.lineTo(tx, ty);
        ctx.stroke();
      }

      if (s.running) { drawShip(s, angle, rad); }
      else if (death && death.age < HIT_STOP) {
        ctx.save();ctx.translate(death.x,death.y);ctx.rotate(death.angle);
        ctx.globalAlpha=1;ctx.drawImage(ship.canvas,-death.w/2,-death.h/2,death.w,death.h);ctx.restore();
      } else if (death) { drawDeath(death); }

      // sparks
      for (i = 0; i < sparks.length; i++) {
        p = sparks[i];
        ctx.globalAlpha = clamp(p.life, 0, 1) * 0.95;
        ctx.fillStyle = '#ffffff';
        ctx.fillRect(p.x - p.size / 2, p.y - p.size / 2, p.size, p.size);
      }

      // score pops
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      for (i = 0; i < pops.length; i++) {
        p = pops[i];
        ctx.globalAlpha = clamp(p.life, 0, 1) * 0.9;
        ctx.fillStyle = 'rgba(255,255,255,0.9)';
        ctx.font = font(PX * 0.052, 600);
        ctx.fillText(p.text, xOf(p.a, p.r), yOf(p.a, p.r) - (1 - p.life) * PX * 0.07);
      }

      ctx.globalAlpha = 1;
      ctx.restore();

      drawHud(s);

    }

    function drawHud(s) {
      var scoreY, scoreX, scoreSize, bestY, bestX, bestSize, multY, multX, multSize, barY, barX, barW;
      scoreX = CX;
      bestX = CX;
      multX = CX;

      if (HUDMODE === 'band') {
        scoreY = BAND * 0.60;
        scoreSize = clamp(BAND * 0.135, 18, 36);
        bestY = BAND * 0.20;
        bestSize = clamp(BAND * 0.055, 10, 15);
        multY = H - BAND * 0.30;
        multSize = clamp(BAND * 0.11, 13, 30);
        barY = H - BAND * 0.30 + multSize * 1.02;
        barW = Math.min(W * 0.46, 240);
      } else if (HUDMODE === 'side') {
        scoreX = (CX - ARENA) / 2;
        scoreSize = clamp(SIDEB * 0.34, 20, 68);
        scoreY = CY - scoreSize * 0.10;
        bestY = CY + scoreSize * 0.74;
        bestSize = clamp(SIDEB * 0.085, 9, 14);
        bestX = (CX - ARENA) / 2;
        multX = (W + CX + ARENA) / 2;
        multSize = clamp(SIDEB * 0.20, 13, 30);
        multY = CY;
        barY = CY + multSize * 0.95;
        barW = Math.min(SIDEB * 0.74, 180);
      } else {
        bestY = CY - PX * 0.30;
        bestSize = PX * 0.038;
        scoreY = CY + PX * 0.30;
        scoreSize = PX * 0.115;
        multY = CY + PX * 0.40;
        multSize = PX * 0.052;
        barY = CY + PX * 0.465;
        barW = Math.min(PX * 0.62, 150);
      }

      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';

      if (s.running) {
        ctx.fillStyle = COL.best;
        ctx.font = font(bestSize, 600);
        spaced('BEST ' + s.best, bestX, bestY, bestSize * 0.14);

        ctx.fillStyle = 'rgba(255,255,255,0.55)';
        ctx.font = font(scoreSize, 400);
        ctx.fillText(String(Math.floor(s.score)), scoreX, scoreY);

        // the multiplier lives in the bottom band whether or not it is lit, so
        // the tall-phone layout has weight at both ends
        var mt = multT(s.mult);
        ctx.fillStyle = s.mult > 1.02 ? multColor(s.mult) : 'rgba(255,255,255,0.40)';
        ctx.font = font(multSize * (1 + 0.20 * mt), 700);
        ctx.fillText('x' + (Math.round(s.mult * 10) / 10), multX, multY);

        ctx.globalAlpha = 0.14;
        ctx.fillStyle = '#ffffff';
        ctx.fillRect(multX - barW / 2, barY, barW, 2.5);
        ctx.globalAlpha = s.mult > 1.02 ? 0.9 : 0.22;
        ctx.fillStyle = s.mult > 1.02 ? multColor(s.mult) : '#ffffff';
        ctx.fillRect(multX - barW / 2, barY, barW * mt, 2.5);
        ctx.globalAlpha = 1;
      } else {
        // the burst gets the frame to itself first; the overlay lands after it
        if (death && death.age < RETRY_AFTER) { return; }
        ctx.fillStyle = 'rgba(3,5,10,0.55)';
        ctx.fillRect(0, 0, W, H);

        ctx.fillStyle = '#ffffff';
        ctx.font = font(PX * 0.20, 700);
        ctx.fillText(String(Math.floor(s.score)), CX, CY - PX * 0.03);

        ctx.fillStyle = s.newBest ? COL.mult : COL.best;
        ctx.font = font(clamp(PX * 0.048, 10, 22), 600);
        spaced(s.newBest ? 'NEW BEST' : 'BEST ' + s.best, CX, CY + PX * 0.11, PX * 0.012);

        var pulse2 = 0.5 + 0.5 * Math.sin(performance.now() / 300);
        ctx.globalAlpha = performance.now() - deadAtWall < CFG.RESTART_LOCK * 1000 ? 0.3 : (0.45 + 0.55 * pulse2);
        ctx.fillStyle = 'rgba(255,255,255,0.75)';
        ctx.font = font(clamp(PX * 0.062, 11, 26), 700);
        spaced('TAP TO RETRY', CX, CY + PX * 0.235, PX * 0.012);
        ctx.globalAlpha = 1;
      }
    }

    var deadAtWall = 0;

    function doFlip() {
      var s = sim.state();
      if (!s.running) {
        if (death && death.age < RETRY_AFTER) { return; }
        deadAtWall = 0;
        death = null; seenDead = false;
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
      if (death && sim.state().running) { death=null; seenDead=false; }
      var frozen = death && death.age < HIT_STOP ? Math.min(dt,HIT_STOP-death.age) : 0;
      if (death) { death.age += dt; }
      dt -= frozen;
      if (death && death.age < HIT_STOP && frozen > 0) { requestAnimationFrame(frame); return; }
      clock += dt;
      acc += dt;

      var guard = 0;
      while (acc >= CFG.STEP && guard++ < 40) {
        sim.step(CFG.STEP);
        acc -= CFG.STEP;
        syncEffects();
        if (death && death.age === 0) { clock-=dt; acc=0; dt=0; break; }
      }
      tickFx(dt);

      var s2 = sim.state();
      if (!s2.running && !s2._saved) {
        s2._saved = true;
        deadAtWall = performance.now();
        if (s2.best > readBest()) { writeBest(s2.best); }
      }
      if (s2 !== lastState) { lastState = s2; trail.length = 0; sparks.length = 0; waves.length = 0; pops.length = 0; streaks.length = 0; }

      render(death && death.age < HIT_STOP ? 1 : acc / CFG.STEP);
      requestAnimationFrame(frame);
    }

    if (tuning) {
      var st = sim.state();
      var sample = [[.47,1,0],[.89,0,1],[1.69,1,1],[2.67,0,0],[3.35,1,0],[4.06,0,1],[4.91,0,0],[5.85,1,1]];
      st.shards = sample.map(function(p) {
        var sz=CFG.SHARD_SIZES[p[2]];
        return {a:p[0]+TAU,ring:p[1],w:sz[0],h:sz[1]};
      });
      st.orbs=[{a:TAU+.47,ring:0,bait:true},{a:TAU+2.19,ring:1,bait:false},{a:TAU+3.65,ring:0,bait:true},{a:TAU+5.48,ring:1,bait:true}];
      st.angle=TAU-.26; st.score=248; st.mult=2.5;
      // Same star renderer; deterministic stars for side-by-side comparisons.
      buildStars(mulberry32(410));
      return { draw: function () {
        resize();
        st.rOut=CFG.R_OUT;
        st.rIn=Math.max(.06, CFG.R_OUT - previewPx(sizes().gap)/PX);
        st.r=st.rOut;
        clock=1.2;
        ship=null; trail.length=0;
        render(1);
      } };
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

    buildStars();
    resize();
    buildShip(shipLength());
    shipParts();
    burstImage();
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
      resize: resize,
      shipSprite: function () { return ship; },
      buildShipAt: function (l) { return buildShip(l); }
    };
  }

  return { TUNE_DEFAULTS: TUNE_DEFAULTS, VERSION: apiVersion, createSim: createSim, boot: boot, CFG: CFG, omegaAt: omegaAt, reactionAt: reactionAt };
});
