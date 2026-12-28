/* Exact finite test for the integral divisor model. No network or libraries needed.
   Run with node partitions.js
   Each block is a bit mask. Vertices are partitions; an edge merges two blocks,
   or backwards splits one. The graph is computed independently of the formula. */
(function (scope) {
  "use strict";
  function formula(n, j) {
    let d = 1;
    for (let a = 1; a <= j; a++) if (n % a === 0) d = a;
    return [Math.ceil(n / j), j === 1 ? n : Math.min(n / d, Math.ceil(n / (j - 1))), n / d, n];
  }
  function build(n, maxJ = n, maxK = n) {
    if (![n,maxJ,maxK].every(Number.isInteger) || n < 1 || n > 10 || maxJ < 1 || maxK < 1)
      throw new RangeError("Choose n in [1,10] and positive integer bounds.");
    const size = new Uint8Array(1 << n), mask = (1<<n)-1;
    for (let i=1;i<=mask;i++) size[i]=size[i>>1]+(i&1);
    const canon = blocks => blocks.sort((a,b)=>(a & -a)-(b & -b)).join(",");
    const parts=[], byKey = new Map();
    function visit(i, blocks) {
      if (i===n) {
        byKey.set(blocks.join(","),parts.length);
        parts.push(blocks.slice()); return;
      }
      const bit = 1<<i;
      for (let j=0;j<blocks.length;j++) if (size[blocks[j]]<maxK) {
        blocks[j] |= bit; visit(i+1,blocks); blocks[j] ^= bit;
      }
      if (blocks.length<maxJ) { blocks.push(bit); visit(i+1,blocks); blocks.pop(); }
    }
    visit(0,[]);
    const cap=parts.map(p=>Math.max(...p.map(a=>size[a])));
    const rotate=b=>(b>>1)|((b&1)<<(n-1));
    const image=parts.map(p=>byKey.get(canon(p.map(rotate))));
    if (image.some(i=>i===undefined)) throw new Error("Image missing");
    const ordered=parts.map(p=>p.every(b=>rotate(b)===b));
    const adj=parts.map(()=>[]);
    let edgeCount=0;
    for (const [a,p] of parts.entries()) for(let i=0;i<p.length;i++) for(let j=i+1;j<p.length;j++) {
      if (size[p[i]|p[j]]>maxK) continue;
      const v=p.slice(); v[i]|=v[j]; v.splice(j,1);
      const b=byKey.get(v.join(","));
      if (b===undefined) throw new Error("Merge missing");
      adj[a].push(b); adj[b].push(a); edgeCount++;
    }
    function analyze(j,k,findPath=false) {
      if (j>maxJ || k>maxK) throw new RangeError("Budget exceeds enumeration.");
      const comp=new Int32Array(parts.length).fill(-1), queue=new Int32Array(parts.length);
      let count=0, cc=0, fixed=0, fixedCC=0, labeled=0, firstFixed=-1, firstFixedCC=-1;
      const ok=v=>cap[v]<=k && parts[v].length<=j;
      for(let v=0;v<parts.length;v++){
        if (!ok(v)) continue;
        count++;
        if (image[v]===v) {fixed++; if(firstFixed<0) firstFixed=v;}
        if (ordered[v]) labeled++;
        if(comp[v]>=0) continue;
        let h=0,t=0;
        comp[v]=cc; queue[t++]=v;
        while(h<t) for(const u of adj[queue[h++]]) if(comp[u]<0 && ok(u)) {
          comp[u]=cc; queue[t++]=u;
        }
        if(comp[image[v]]===cc){fixedCC++; if(firstFixedCC<0)firstFixedCC=v;}
        cc++;
      }
      const witness=firstFixed<0?firstFixedCC:firstFixed;
      let path=[];
      if(findPath && witness>=0){
        const pred=new Int32Array(parts.length).fill(-1);
        let h=0,t=0, target=image[witness];
        pred[witness]=witness;queue[t++]=witness;
        while(h<t && pred[target]<0) for(const u of adj[queue[h++]]) if(pred[u]<0 && ok(u)){
          pred[u]=queue[h-1];queue[t++]=u;
        }
        if(pred[target]<0) throw new Error("Missing path");
        for(let u=target;;u=pred[u]) {path.push(parts[u]); if(u===witness)break;}
        path.reverse();
      }
      return {count,cc,fixedCC,fixed,labeled,path,example:count ? parts.find((_,i)=>ok(i)) : null};
    }
    return {analyze,vertices:parts.length,edgeCount};
  }
  function display(p,n){
    return p.map(a=>Array.from({length:n},(_,i)=>i+1).filter(i=>a&(1<<(i-1))).join(",")).join(" | ");
  }
  function check(){
    const bell=[1,1,2,5,15,52,203,877,4140,21147,115975];
    let checks=0, profiles=0;
    for(let n=1;n<=10;n++){
      const graph=build(n);
      if(graph.vertices!==bell[n]) throw new Error("Wrong Bell number");
      for(let j=1;j<=n;j++){
        const bounds=formula(n,j), observed=[0,0,0,0];
        for(let k=1;k<=n;k++){
          const q=graph.analyze(j,k);
          const counts=[q.count,q.fixedCC,q.fixed,q.labeled];
          counts.forEach((c,i)=>{
            if(c&&!observed[i])observed[i]=k;
            if((c>0)!==(k>=bounds[i])) throw new Error(JSON.stringify({n,j,k,i,c,bounds}));
          });
          checks++;
          if((n===5&&j===3&&k<=3)||(n===10&&j===4&&[3,4,5].includes(k)))
            console.log("n="+n+" j="+j+" k="+k+" vertices="+q.count+" components="+q.cc+" fixedComponents="+q.fixedCC+" fixedPartitions="+q.fixed);
        }
        if(n===5&&j===3||n===10&&j===4){
          console.log("thresholds",observed.join(" / "));
          graph.analyze(j,observed[1],true).path.forEach(p=>console.log("  "+display(p,n)));
        }
        profiles++;
      }
    }
    console.log("PASS: "+profiles+" (n,j) profiles, "+checks+" (n,j,k) graphs, "+(checks*4)+" threshold comparisons. Integral model only.");
  }
  const api={formula,build,display,check};
  if(typeof module!=="undefined" && module.exports) {
    module.exports=api;
    if(require.main===module)check();
  } else scope.PartitionTest=api;
})(globalThis);
