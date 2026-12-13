'use strict';
(function () {
  var shipped = Ringfall.TUNE_DEFAULTS, key = 'ringfall.tuner.v1';
  var groups = [
    ['Field', ['orbit','Orbit diameter',220,388], ['gap','Lane gap',20,102]],
    ['Bodies', ['planet','Planet diameter',26,210]], ['Player',['ship','Ship width',26,118]],
    ['Debris',['rockMin','Smallest rock',10,70],['rockMax','Largest rock',12,88],['satellite','Satellite width',12,72]],
    ['Pickups',['cell','Cell glow diameter',10,54]], ['Style',['outline','Outline weight',1,6]]
  ];
  var fields = groups.flatMap(function (g) {return g.slice(1);});
  var sliders = document.getElementById('sliders'), frame = document.getElementById('window');
  var canvas = document.getElementById('preview-canvas'), text = document.getElementById('json'), status = document.getElementById('status');
  var portrait = document.getElementById('portrait'), landscape = document.getElementById('landscape');
  var tuning = {settings:load(),width:390,height:844}, renderer = Ringfall.boot(canvas,tuning), raf = 0, isLandscape = false;
  var rows = {}, full = false, fullButton = document.getElementById('full');
  function read(raw) { try { return JSON.parse(raw); } catch (err) { return null; } }
  function fromHash() { try {return read(decodeURIComponent(location.hash.slice(1)));} catch (err) {return null;} }
  function clean(obj) {
    var vals = {};
    fields.forEach(function (f) {
      var n = obj && obj[f[0]];
      vals[f[0]] = typeof n === 'number' && Number.isFinite(n) ? Math.min(f[3],Math.max(f[2],Math.round(n*10)/10)) : shipped[f[0]];
    });
    if(vals.rockMin>vals.rockMax){ vals.rockMin=vals.rockMax; }
    return vals;
  }
  function load() {
    var hash = fromHash();
    if (hash && typeof hash === 'object') { return clean(hash); }
    try {return clean(read(localStorage.getItem(key)));} catch (err) {return clean(null);}
  }
  function draw() {
    if (raf) {return;}
    raf=requestAnimationFrame(function () {raf=0;renderer.draw();});
  }
  function fit() {
    var scale = full ? 1 : Math.min(1,(frame.clientWidth)/tuning.width,((innerWidth<=650? .42 : .70)*innerHeight)/tuning.height);
    canvas.style.width = tuning.width*scale+'px'; canvas.style.height = tuning.height*scale+'px';
  }
  function refresh() {
    var json=JSON.stringify(tuning.settings);
    text.value=json;
    fields.forEach(function(f){var k=f[0], n=tuning.settings[k]; rows[k][0].value=n;rows[k][1].textContent=n+' px';});
    try {localStorage.setItem(key,json);} catch (err) {}
    try {history.replaceState(null,'','#'+encodeURIComponent(json));} catch (err) {}
    status.textContent='';
    draw();
  }
  function setView(wide) {
    isLandscape=wide;
    tuning.width=wide?640:390; tuning.height=wide?480:844;
    document.getElementById('dims').textContent=tuning.width+' × '+tuning.height;
    portrait.setAttribute('aria-pressed', !wide); landscape.setAttribute('aria-pressed', wide);
    fit(); draw();
  }
  groups.forEach(function(group) {
    var fset=document.createElement('fieldset'), legend=document.createElement('legend');legend.textContent=group[0];fset.append(legend);sliders.append(fset);
    group.slice(1).forEach(function(f){
      var k=f[0], row=document.createElement('div');row.className='row';
      row.innerHTML='<div class="rowtop"><label for="size-'+k+'">'+f[1]+'</label><output for="size-'+k+'"></output></div><div class="shipped" id="shipped-'+k+'">Shipped: '+shipped[k]+' px'+ (k==='rockMin'||k==='rockMax'?' (approx.)':'')+'</div><input id="size-'+k+'" type="range" min="'+f[2]+'" max="'+f[3]+'" step="0.1" aria-describedby="shipped-'+k+'">';
      rows[k]=[row.querySelector('input'),row.querySelector('output')];
      var slider = rows[k][0], stepper = document.createElement('div');
      stepper.className = 'stepper';
      rows[k][1].after(stepper);
      [1, -1].forEach(function(direction) {
        var button = document.createElement('button');
        button.type = 'button';
        button.textContent = direction < 0 ? '↓' : '↑';
        button.setAttribute('aria-label', (direction < 0 ? 'Decrease ' : 'Increase ') + f[1].toLowerCase() + ' by 0.1 px');
        button.addEventListener('click', function() {
          var before = slider.value;
          if (direction < 0) { slider.stepDown(); } else { slider.stepUp(); }
          if (slider.value !== before) { slider.dispatchEvent(new Event('input', {bubbles:true})); }
        });
        stepper.append(button);
      });
      rows[k][0].addEventListener('input',function(e){
        tuning.settings[k]=Number(e.target.value);
        if(k==='rockMin'&&tuning.settings.rockMin>tuning.settings.rockMax){tuning.settings.rockMax=tuning.settings.rockMin;}
        if(k==='rockMax'&&tuning.settings.rockMax<tuning.settings.rockMin){tuning.settings.rockMin=tuning.settings.rockMax;}
        refresh();
      });
      fset.append(row);
    });
  });
  portrait.addEventListener('click',function(){setView(false);});landscape.addEventListener('click',function(){setView(true);});
  document.getElementById('reset').addEventListener('click',function(){tuning.settings=clean(null);refresh();status.textContent='Reset to shipped sizes.';});
  document.getElementById('copy').addEventListener('click',async function(){
    try {await navigator.clipboard.writeText(text.value); status.textContent='Copied.';}
    catch(err){text.focus();text.select();status.textContent='Select and copy the JSON above.';}
  });
  fullButton.addEventListener('click',function(){
    full=!full;frame.parentElement.classList.toggle('full',full);fullButton.setAttribute('aria-pressed',full);fullButton.textContent=full?'Fit preview':'Full-size preview';fit();
  });
  addEventListener('hashchange',function(){tuning.settings=load();refresh();});
  addEventListener('resize',function(){setView(isLandscape);});
  setView(false);refresh();
})();
