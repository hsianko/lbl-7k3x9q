/* 拍照辨識廠牌：在手機瀏覽器內用 OCR 讀標籤文字，再與範例標籤比對。照片不會上傳。 */
(function(){
  var $=function(i){return document.getElementById(i)};
  var esc=function(s){return String(s==null?"":s).replace(/[&<>"]/g,function(c){return {"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;"}[c]})};
  var mask=$("scanMask"), dlg=$("scanDlg"), file=$("scanFile");
  var src=null;            // 原始照片（canvas）
  var crop=null;           // {x,y,w,h} 以 src 像素計
  var worker=null, workerP=null, REF=null, busy=false;
  var STOP={PCS:1,QTY:1,DATE:1,LOT:1,ROHS:1,MADE:1,TAIWAN:1,CHINA:1,JAPAN:1,KOREA:1,PART:1,WEIGHT:1,PAGE:1,THAILAND:1};

  /* ---------- 工具 ---------- */
  function loadScript(u){return new Promise(function(ok,no){var s=document.createElement("script");s.src=u;s.onload=ok;s.onerror=function(){no(new Error("載入失敗 "+u))};document.head.appendChild(s)})}
  function abs(p){return new URL(p,location.href).href}
  function norm(t){return t.toUpperCase().replace(/[OQ]/g,"0").replace(/[IL|!]/g,"1").replace(/S/g,"5").replace(/B/g,"8").replace(/Z/g,"2").replace(/G/g,"6")}
  function tokens(text){
    var seen={},out=[];
    (text||"").toUpperCase().split(/[^A-Z0-9]+/).forEach(function(w){
      if(w.length<4||STOP[w]||!/[A-Z]/.test(w)||/^[0-9.]+[UNPM]?F$/.test(w))return;
      var n=norm(w); if(!seen[n]){seen[n]=1;out.push(n)}
    });
    return out;
  }
  function lev(a,b){
    var m=a.length,n=b.length; if(Math.abs(m-n)>3)return 99;
    var p=[],i,j; for(j=0;j<=n;j++)p[j]=j;
    for(i=1;i<=m;i++){var prev=p[0];p[0]=i;for(j=1;j<=n;j++){var t=p[j];p[j]=Math.min(p[j]+1,p[j-1]+1,prev+(a[i-1]===b[j-1]?0:1));prev=t}}
    return p[n];
  }
  function sim(a,b){var L=Math.max(a.length,b.length);var d=lev(a,b);return d>=99?0:1-d/L}

  /* ---------- OCR ---------- */
  function getWorker(setMsg){
    if(workerP)return workerP;
    workerP=(async function(){
      setMsg("載入辨識元件（第一次約需數秒）…");
      await loadScript("vendor/tesseract/tesseract.min.js");
      var w=await Tesseract.createWorker("eng",1,{
        workerPath:abs("vendor/tesseract/worker.min.js"),
        corePath:abs("vendor/tesseract/core"),
        langPath:abs("vendor/tesseract/lang"),
        gzip:true,workerBlobURL:false,cacheMethod:"none"
      });
      worker=w; return w;
    })();
    workerP.catch(function(){workerP=null});
    return workerP;
  }
  function gray(cv){
    var c=document.createElement("canvas");c.width=cv.width;c.height=cv.height;
    var x=c.getContext("2d");x.drawImage(cv,0,0);
    var im=x.getImageData(0,0,c.width,c.height),d=im.data,n=c.width*c.height,hist=new Uint32Array(256),i;
    for(i=0;i<n;i++){var g=(d[i*4]*0.299+d[i*4+1]*0.587+d[i*4+2]*0.114)|0;d[i*4]=g;hist[g]++}
    var lo=0,hi=255,acc=0,cut=n*0.01;
    for(i=0;i<256;i++){acc+=hist[i];if(acc>cut){lo=i;break}}
    acc=0;for(i=255;i>=0;i--){acc+=hist[i];if(acc>cut){hi=i;break}}
    var span=Math.max(40,hi-lo);
    for(i=0;i<n;i++){var v=Math.max(0,Math.min(255,((d[i*4]-lo)*255/span)|0));d[i*4]=d[i*4+1]=d[i*4+2]=v;d[i*4+3]=255}
    x.putImageData(im,0,0);return c;
  }
  function scaleTo(cv,target){
    var s=target/Math.max(cv.width,cv.height); if(s>3)s=3;
    if(Math.abs(s-1)<0.05)return cv;
    var c=document.createElement("canvas");c.width=Math.round(cv.width*s);c.height=Math.round(cv.height*s);
    var x=c.getContext("2d");x.imageSmoothingQuality="high";x.drawImage(cv,0,0,c.width,c.height);return c;
  }
  // 以文字行的水平投影估計傾斜角度
  function tilt(cv){
    var s=scaleTo(cv,420),x=s.getContext("2d"),w=s.width,h=s.height;
    var d=x.getImageData(0,0,w,h).data,g=new Float32Array(w*h),i,j;
    for(i=0;i<w*h;i++)g[i]=d[i*4];
    // 區域平均（盒狀模糊）以取得局部門檻
    var r=Math.max(6,(Math.max(w,h)/35)|0),ii=new Float64Array((w+1)*(h+1));
    for(j=0;j<h;j++){var rs=0;for(i=0;i<w;i++){rs+=g[j*w+i];ii[(j+1)*(w+1)+i+1]=ii[j*(w+1)+i+1]+rs}}
    var xs=[],ys=[];
    for(j=0;j<h;j++)for(i=0;i<w;i++){
      var x0=Math.max(0,i-r),x1=Math.min(w,i+r+1),y0=Math.max(0,j-r),y1=Math.min(h,j+r+1);
      var sum=ii[y1*(w+1)+x1]-ii[y0*(w+1)+x1]-ii[y1*(w+1)+x0]+ii[y0*(w+1)+x0];
      var avg=sum/((x1-x0)*(y1-y0));
      if(g[j*w+i]<avg-18){xs.push(i);ys.push(j)}
    }
    if(xs.length<200)return 0;
    var best=0,bs=-1,a;
    for(a=-40;a<=40;a++){
      var t=a*Math.PI/180,sn=Math.sin(t),cs=Math.cos(t),bins={},k,mn=1e9;
      for(k=0;k<xs.length;k++){var y=Math.floor((-xs[k]*sn+ys[k]*cs)/2);bins[y]=(bins[y]||0)+1}
      var sc=0;for(var key in bins)sc+=bins[key]*bins[key];
      if(sc>bs){bs=sc;best=a}
    }
    return best;
  }
  function rotate(cv,deg){
    var t=deg*Math.PI/180,w=cv.width,h=cv.height,sn=Math.abs(Math.sin(t)),cs=Math.abs(Math.cos(t));
    var c=document.createElement("canvas");c.width=Math.ceil(w*cs+h*sn);c.height=Math.ceil(w*sn+h*cs);
    var x=c.getContext("2d");x.fillStyle="#fff";x.fillRect(0,0,c.width,c.height);
    x.translate(c.width/2,c.height/2);x.rotate(t);x.drawImage(cv,-w/2,-h/2);return c;
  }
  async function ocr(cv,setMsg){
    var w=await getWorker(setMsg);
    var g=gray(cv),ang=tilt(g),base=Math.abs(ang)>=4?rotate(g,-ang):g;
    var jobs=[[scaleTo(base,2300),"3"],[scaleTo(base,1500),"3"],[scaleTo(base,1900),"11"]];
    if(base!==g)jobs.push([scaleTo(g,1900),"3"]);
    var text="",i;
    for(i=0;i<jobs.length;i++){
      setMsg("辨識中（"+(i+1)+"/"+jobs.length+"）…");
      await w.setParameters({tessedit_pageseg_mode:jobs[i][1]});
      text+="\n"+(await w.recognize(jobs[i][0])).data.text;
    }
    return {text:text,angle:ang};
  }

  /* ---------- 比對 ---------- */
  async function loadRef(){
    if(REF)return REF;
    var r=await fetch("ocr_index.json").then(function(x){return x.json()});
    var data=window.App.data(),map={};
    var FULL={};
    function add(f,sheet){if(!f)return;var bn=f.split("/").pop();FULL[bn]=f;(map[bn]=map[bn]||{})[sheet]=1}
    data.forEach(function(b){
      (b.imgs||[]).forEach(function(f){add(f,b.sheet)});
      (b.items||[]).forEach(function(it){add(it.img,b.sheet)});
      (b.sections||[]).forEach(function(s){add(s.img,b.sheet);(s.rimgs||[]).forEach(function(f){add(f,b.sheet)})});
      (b.blocks||[]).forEach(function(bl){(bl.imgs||[]).forEach(function(f){add(f,b.sheet)})});
    });
    var rules=[];try{rules=await fetch("rules.json").then(function(x){return x.json()})}catch(e){}
    var df={},N=0,imgs=[];
    Object.keys(r).forEach(function(f){
      if(!map[f])return; N++;
      var set={};r[f].forEach(function(t){set[t]=1});
      Object.keys(set).forEach(function(t){df[t]=(df[t]||0)+1});
      imgs.push({f:f,t:r[f],sheets:Object.keys(map[f])});
    });
    // 廠牌英文名稱關鍵字
    var kw=[];
    data.forEach(function(b){
      (String(b.brand).match(/[A-Za-z]{4,}/g)||[]).forEach(function(w){kw.push({k:norm(w),sheet:b.sheet,raw:w.toUpperCase()})});
    });
    REF={imgs:imgs,df:df,N:N,kw:kw,data:data,rules:rules,full:FULL};return REF;
  }
  function matchText(text){
    var R=REF,q=tokens(text),res={};
    function put(sheet,score,img,why){
      var o=res[sheet]||(res[sheet]={sheet:sheet,score:0,img:null,best:0,why:{}});
      if(img){if(score>o.best){o.best=score;o.img=img}}
      o.score+=0; return o;
    }
    // 1) 範例圖文字相似度
    R.imgs.forEach(function(im){
      var s=0,hit=[];
      q.forEach(function(t){
        var b=0,bt=null;
        im.t.forEach(function(r){
          var sm=t===r?1:(t.length>=5&&r.length>=5?sim(t,r):0);
          if(sm>b){b=sm;bt=r}
        });
        if(b>=0.75&&bt){
          var idf=Math.log(1+R.N/(R.df[bt]||1));
          s+=b*b*idf*Math.min(t.length,10)/6;hit.push(t);
        }
      });
      if(s>0)im.sheets.forEach(function(sh){var o=put(sh,s,im.f);o.score=Math.max(o.score,s);hit.forEach(function(h){o.why[h]=1})});
    });
    // 2) 廠牌英文名
    R.kw.forEach(function(k){
      q.forEach(function(t){
        if(t.length<4)return;
        if(sim(t,k.k)>=0.8){var o=put(k.sheet,0,null);o.score+=8;o.why[k.raw]=1;o.brand=true}
      });
    });
    var up=String(text||"").toUpperCase();
    (R.rules||[]).forEach(function(ru){
      try{if(new RegExp(ru.re).test(up)){var o=put(ru.sheet,0,null);o.score+=ru.w;o.why[ru.note]=1;o.rule=ru}}catch(e){}
    });
    var list=Object.keys(res).map(function(k){return res[k]});
    list.forEach(function(o){if(!o.img){var im=R.imgs.filter(function(x){return x.sheets.indexOf(o.sheet)>=0})[0];if(im)o.img=im.f}});
    list.sort(function(a,b){return b.score-a.score});
    return list.filter(function(o){return o.score>=4}).slice(0,4);
  }

  /* ---------- 畫面 ---------- */
  function open(){mask.classList.add("on");document.body.style.overflow="hidden"}
  function close(){file.value="";mask.classList.remove("on");document.body.style.overflow="";src=null;crop=null}
  function head(t){return '<h2>'+t+'</h2>'}
  function showCrop(){
    dlg.innerHTML=head("框出標籤範圍")+
      '<p class="hint">用手指在照片上拖出一個框，只框標籤本身，辨識會更準。不框就辨識整張。</p>'+
      '<div class="cropbox" id="cb"><canvas id="cv"></canvas><div class="sel" id="sel"></div></div>'+
      '<div class="row2"><button class="pri" id="go">開始辨識</button><button id="again">重新選照片</button><button id="cancel">取消</button></div>'+
      '<div class="prog" id="msg"></div>';
    var cv=$("cv");cv.width=src.width;cv.height=src.height;cv.getContext("2d").drawImage(src,0,0);
    var cb=$("cb"),sel=$("sel"),st=null;
    function pt(e){var r=cb.getBoundingClientRect();return {x:Math.max(0,Math.min(1,(e.clientX-r.left)/r.width)),y:Math.max(0,Math.min(1,(e.clientY-r.top)/r.height))}}
    function draw(a,b){
      var x0=Math.min(a.x,b.x),y0=Math.min(a.y,b.y),x1=Math.max(a.x,b.x),y1=Math.max(a.y,b.y);
      sel.style.display="block";sel.style.left=x0*100+"%";sel.style.top=y0*100+"%";sel.style.width=(x1-x0)*100+"%";sel.style.height=(y1-y0)*100+"%";
      if(x1-x0>0.04&&y1-y0>0.04)crop={x:x0*src.width,y:y0*src.height,w:(x1-x0)*src.width,h:(y1-y0)*src.height};else crop=null;
    }
    cb.addEventListener("pointerdown",function(e){st=pt(e);cb.setPointerCapture(e.pointerId);draw(st,st)});
    cb.addEventListener("pointermove",function(e){if(st)draw(st,pt(e))});
    cb.addEventListener("pointerup",function(){st=null});
    $("go").onclick=run;$("again").onclick=function(){file.value="";file.click()};$("cancel").onclick=close;
  }
  async function run(){
    if(busy)return; busy=true;
    var msg=$("msg"),btn=$("go"),setMsg=function(t){msg.textContent=t};btn.disabled=true;
    try{
      var c=crop||{x:0,y:0,w:src.width,h:src.height};
      var cv=document.createElement("canvas");cv.width=Math.round(c.w);cv.height=Math.round(c.h);
      cv.getContext("2d").drawImage(src,c.x,c.y,c.w,c.h,0,0,cv.width,cv.height);
      var r=await ocr(cv,setMsg);
      setMsg("比對中…");await loadRef();
      showResult(r.text);
    }catch(e){
      setMsg("辨識失敗："+(e&&e.message?e.message:e)+"。請重試，或改用搜尋框。");btn.disabled=false;
    }
    busy=false;
  }
  function showResult(text){
    var list=matchText(text);
    var clean=text.split("\n").map(function(l){return l.trim()}).filter(function(l){return l.replace(/[^A-Za-z0-9]/g,"").length>=3}).join("\n");
    var h=head("辨識結果")+'<p class="hint">請確認下面的候選廠牌，再按「查看解碼檔」。</p>';
    if(list.length){
      list.forEach(function(o){
        var b=REF.data.filter(function(x){return x.sheet===o.sheet})[0];
        h+='<div class="cand"><img src="img/'+esc(REF.full[o.img]||o.img)+'" alt="範例標籤"><div class="ct"><b>'+esc(b.brand)+'</b><small>'+esc(b.company)+'　'+esc(b.code)+'</small>'+
           '<small>比對到：'+esc(Object.keys(o.why).slice(0,5).join("、")||"相似文字")+'</small><button data-pick="'+esc(o.sheet)+'">查看解碼檔</button></div></div>';
      });
    }else{
      h+='<p class="hint" style="color:var(--accent)">沒有找到相似的廠牌。可以修改下方文字後重新比對，或關閉後改用搜尋框。</p>';
    }
    h+='<p class="hint">讀到的文字（可修改後重新比對）：</p><textarea id="ocrText" spellcheck="false">'+esc(clean)+'</textarea>'+
       '<div class="row2"><button class="pri" id="rematch">重新比對</button><button id="again">重拍／重選</button><button id="cancel">關閉</button></div>';
    dlg.innerHTML=h;
    $("rematch").onclick=function(){showResult($("ocrText").value)};
    $("again").onclick=function(){file.value="";file.click()};$("cancel").onclick=close;
    dlg.querySelectorAll("[data-pick]").forEach(function(btn){btn.onclick=function(){var s=btn.getAttribute("data-pick");close();window.App.select(s)}});
  }
  async function loadImage(f){
    var bmp=null;
    try{bmp=await createImageBitmap(f,{imageOrientation:"from-image"})}catch(e){}
    if(!bmp){
      bmp=await new Promise(function(ok,no){var u=URL.createObjectURL(f),im=new Image();im.onload=function(){ok(im)};im.onerror=no;im.src=u});
    }
    var w=bmp.width||bmp.naturalWidth,h=bmp.height||bmp.naturalHeight,s=Math.min(1,3000/Math.max(w,h));
    var c=document.createElement("canvas");c.width=Math.round(w*s);c.height=Math.round(h*s);
    c.getContext("2d").drawImage(bmp,0,0,c.width,c.height);return c;
  }
  $("scanBtn").addEventListener("click",function(){file.value="";file.click()});
  file.addEventListener("change",async function(){
    var f=file.files&&file.files[0];if(!f)return;
    open();dlg.innerHTML=head("讀取照片中…");
    try{src=await loadImage(f);crop=null;showCrop()}
    catch(e){dlg.innerHTML=head("照片讀取失敗")+'<div class="row2"><button id="cancel">關閉</button></div>';$("cancel").onclick=close}
  });
  mask.addEventListener("click",function(e){if(e.target===mask&&!busy)close()});
  window.ScanTest={ocr:ocr,matchText:matchText,loadRef:loadRef,tokens:tokens,loadImage:loadImage};
})();
