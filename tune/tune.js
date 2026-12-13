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
  var doneKey=key+'.done', done=readDone(), active=null;
  var progress=document.getElementById('progress'), upcoming=document.getElementById('upcoming'), completed=document.getElementById('done');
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
  function readDone() {
    try {
      var saved=read(localStorage.getItem(doneKey));
      return Array.isArray(saved) ? saved.filter(function(k,i){return fields.some(function(f){return f[0]===k;}) && saved.indexOf(k)===i;}) : [];
    } catch(err) {return [];}
  }
  function saveDone() {try {localStorage.setItem(doneKey,JSON.stringify(done));} catch(err) {}}
  function showSize(k) {
    active=k;
    if(full){fullButton.click();}
    upcoming.open=false;
    updateQueue();
    var panel=document.querySelector('main');
    if(sliders.getBoundingClientRect().bottom>innerHeight || panel.getBoundingClientRect().top<0){
      panel.scrollIntoView({block:'start'});
    }
    var target=k ? rows[k][0] : document.getElementById('copy');
    if(target.getBoundingClientRect().bottom<=innerHeight){target.focus({preventScroll:true});}
  }
  function updateQueue() {
    var remaining=fields.filter(function(f){return !done.includes(f[0]);});
    var next=remaining.some(function(f){return f[0]===active;}) ? active : (remaining[0] && remaining[0][0]);
    active=next;
    progress.textContent=done.length===fields.length ? 'All 9 sizes set. Copy your settings below.' : done.length+' of '+fields.length+' done';
    fields.forEach(function(f){rows[f[0]][2].hidden=f[0]!==next;});
    var list=upcoming.querySelector('ul');list.replaceChildren();
    remaining.filter(function(f){return f[0]!==next;}).forEach(function(f){addRow(list,f,false);});
    upcoming.hidden=!list.children.length;
    var finished=completed.querySelector('ul');finished.replaceChildren();
    done.forEach(function(k){addRow(finished,fields.find(function(f){return f[0]===k;}),true);});
    completed.hidden=!done.length;
  }
  function addRow(list,f,finished) {
    var item=document.createElement('li'), label=document.createElement('span'), button=document.createElement('button');
    label.textContent=f[1]+' · '+tuning.settings[f[0]]+' px';
    label.dataset.valueFor=f[0];label.dataset.label=f[1];
    button.textContent=finished?'Edit':'Tune';button.type='button';
    button.setAttribute('aria-label',(finished?'Edit ':'Tune ')+f[1]);
    button.addEventListener('click',function(){
      if(finished){done=done.filter(function(k){return k!==f[0];});saveDone();}
      showSize(f[0]);
    });
    item.append(label,button);list.append(item);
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
    document.querySelectorAll('[data-value-for]').forEach(function(el){el.textContent=el.dataset.label+' · '+tuning.settings[el.dataset.valueFor]+' px';});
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
    group.slice(1).forEach(function(f){
      var fset=document.createElement('fieldset'), legend=document.createElement('legend');legend.textContent=group[0];fset.append(legend);sliders.append(fset);
      var k=f[0], row=document.createElement('div');row.className='row';
      row.innerHTML='<div class="rowtop"><label for="size-'+k+'">'+f[1]+'</label><output for="size-'+k+'"></output></div><div class="shipped" id="shipped-'+k+'">Shipped: '+shipped[k]+' px'+ (k==='rockMin'||k==='rockMax'?' (approx.)':'')+'</div><input id="size-'+k+'" type="range" min="'+f[2]+'" max="'+f[3]+'" step="0.1" aria-describedby="shipped-'+k+'">';
      rows[k]=[row.querySelector('input'),row.querySelector('output'),fset];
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
      var mark=document.createElement('button');mark.type='button';mark.className='mark';mark.textContent='Mark done';
      mark.setAttribute('aria-label','Mark '+f[1].toLowerCase()+' done');
      mark.addEventListener('click',function(){done.push(k);saveDone();showSize(null);});
      row.append(mark);fset.append(row);
    });
  });
  portrait.addEventListener('click',function(){setView(false);});landscape.addEventListener('click',function(){setView(true);});
  document.getElementById('reset').addEventListener('click',function(){tuning.settings=clean(null);done=[];saveDone();showSize(null);refresh();status.textContent='Reset to shipped sizes.';});
  document.getElementById('copy').addEventListener('click',async function(){
    try {await navigator.clipboard.writeText(text.value); status.textContent='Copied.';}
    catch(err){text.focus();text.select();status.textContent='Select and copy the JSON above.';}
  });
  fullButton.addEventListener('click',function(){
    full=!full;frame.parentElement.classList.toggle('full',full);fullButton.setAttribute('aria-pressed',full);fullButton.textContent=full?'Fit preview':'Full-size preview';fit();
  });
  addEventListener('hashchange',function(){tuning.settings=load();refresh();});
  addEventListener('resize',function(){setView(isLandscape);});
  updateQueue();setView(false);refresh();
})();
