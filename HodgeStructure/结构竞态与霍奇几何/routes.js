// Check and explore the chamber complex without any geometry or graph library.
// Python supplies the real orientations in chambers.json. Reconstruct adjacency
// by covector containment, then compare all distances by a different algorithm.
(function(scope){
"use strict";
const ALL=2**35-1;
const pop0=Array.from({length:4096},(_,i)=>i.toString(2).replaceAll("0","").length);
const pop=a=>pop0[a%4096]+pop0[Math.floor(a/4096)%4096]+pop0[Math.floor(a/(4096**2))];
// Javascript's native bit operations have 32-bit outputs. Keep the top 3 bits.
const xor=(a,b)=>((a^b)>>>0)+(((a/2**32)^(b/2**32))*2**32);
const and=(a,b)=>((a&b)>>>0)+(((a/2**32)&(b/2**32))*2**32);
const has=(a,i)=>Math.floor(a/2**i)%2;
function check(ok,why="check failed"){if(!ok)throw Error(why)}
function make(f){
 const C=new Set();
 for(const [b,z] of f.edges){C.add(b);C.add(b+z)}
 const L=[...C].sort((a,b)=>a-b), K=new Map(L.map((c,i)=>[c,i]));
 check(L.length===982);
 let G=L.map(()=>({})),V4=0;
 for(let [p,z,star] of f.vertices){
   // Reconstruct the incident chambers from the partial sign vector, not
   // from a traversal of the local cyclic order used in the Python code.
   let adj=L.filter(c=>and(c,ALL-z)===p);
   check(adj.length===star.length&&adj.every((c,i)=>c===star[i]),'vertex star');
   if(adj.length===8)V4++;
   for(let a of star)for(let b of star) if(a!==b) {
     let t=K.get(a),u=K.get(b),h=xor(a,b),q=pop(h);
     if(G[t][u]!==undefined)check(q===1);
     const touch=q===1?h:z;
     G[t][u]={j:u,flip:h,touch,q,t:pop(touch)};
   }
 }
 check(V4===70);
 for(let [a,z] of f.edges)check(G[K.get(a)][K.get(a+z)].touch===z);
 G=G.map(obj=>Object.values(obj));
 check(G.reduce((m,v)=>m+v.length,0)===9520);
 check(G.reduce((m,v)=>m+v.filter(x=>x.q===1).length,0)===3640);
 return {L,K,G,f}
}

// Exact number of events, not "at most". Separately optimize each objective.
// Reconstruct a path attaining the least contact count (then the least flips).
function explore(g,src,cap,wall="367"){
 const {L,K,G,f}=g,s=K.get(src),dest=K.get(ALL-src),n=L.length;
 const k=f.triples.indexOf(wall);
 check(k>=0&&s!==undefined&&cap<=35);
 let row=Array(n).fill(null);
 row[s]=[0,0,0,0,0,0,0];  // min contacts, flips, 2 wall minima, max wall flips, witness, wall touches max
 let prior=[],curves=[];
 for(let e=1;e<=cap;e++){
    let next=Array(n).fill(null),back=Array(n).fill(null);
    for(let i=0;i<n;i++)if(row[i]){
      let [t,q,y,v,b,aux,maxT]=row[i];
      for(const edge of G[i]){
        const {j,flip,touch}=edge,u=next[j];
        let c=t+edge.t,x=q+edge.q,c2=aux+edge.q,y0=y+has(touch,k),v0=v+has(flip,k),
            b0=b+has(flip,k),mx=maxT+has(touch,k);
        if(!u||c<u[0]||(c===u[0]&&c2<u[5]))back[j]={i,...edge};
        if(!u)next[j]=[c,x,y0,v0,b0,c2,mx];
        else{
          if(c<u[0]||(c===u[0]&&c2<u[5])){u[0]=c;u[5]=c2}
          u[1]=Math.min(u[1],x);u[2]=Math.min(u[2],y0);u[3]=Math.min(u[3],v0);
          u[4]=Math.max(u[4],b0);u[6]=Math.max(u[6],mx);
        }
      }
    }
    row=next; prior.push(back);
    if(!row[dest])continue;
    const steps=[];let h=dest;
    for(let l=e-1;l>=0;l--){
      const edge=prior[l][h];
      steps.push({from:L[edge.i],to:L[h],...edge});h=edge.i;
    }
    check(h===s);
    check(row[dest][5]===steps.reduce((m,x)=>m+x.q,0));
    curves.push({e,steps:steps.reverse(),cost:row[dest]});
 }
 return curves;
}
function audit(g){
 let {L,K,G,f}=g;
 const n=L.length,dp=Array.from({length:n},()=>new Int16Array(n).fill(500));
 for(let t=0;t<n;t++){dp[t][t]=0;for(let a of G[t])dp[t][a.j]=1}
 // Floyd-Warshall, in contrast to BFS in the other implementation.
 for(let k=0;k<n;k++)for(let a=0;a<n;a++)if(dp[a][k]<500){
   let row=dp[a],step=dp[a][k],r=dp[k];
   for(let j=0;j<n;j++){let sum=step+r[j];if(sum<row[j])row[j]=sum;}
 }
 let hist={},count=0,strict=0,specific=0;
 const order=x=>Array.from({length:n},(_,i)=>i).sort((a,b)=>x[a]-x[b]);
 for(let s=0;s<n/2;s++){
    const dest=n-1-s;
    check(ALL-L[s]===L[dest]);
    const d=dp[s][dest];
    hist[d]=(hist[d]||0)+1;
    const h=L.map(c=>pop(xor(c,L[s])));
    const [mono,clean,flips,touches]=Array.from({length:4},()=>new Int16Array(n).fill(500));
    const ways=Array(n).fill(0n);
    // Track walls which can still use the single required flip along some
    // shortest path. A bitwise union allows a different path for each wall.
    const once=Array(n).fill(0);
    ways[s]=1n; once[s]=ALL; mono[s]=clean[s]=flips[s]=touches[s]=0;
    for(let i of order(h))for(let {j,q,t} of G[i])if(h[i]+q===h[j]){
      mono[j]=Math.min(mono[j],mono[i]+1);
      if(q===t)clean[j]=Math.min(clean[j],clean[i]+1);
    }
    for(let i of order(dp[s]))for(let {j,q,t,flip} of G[i])if(dp[s][i]+1===dp[s][j]){
      flips[j]=Math.min(flips[j],flips[i]+q);
      touches[j]=Math.min(touches[j],touches[i]+t);
      ways[j]+=ways[i];
      const bad=and(flip,xor(L[s],L[i]));
      let bits=and(once[i],ALL-bad);
      once[j]+=bits-and(bits,once[j]);
    }
    const vals=[d,mono[dest],clean[dest],flips[dest],touches[dest]];
    check(vals.every((x,i)=>x===f.stats[L[s]][i]));
    check(ways[dest]===BigInt(f.stats[L[s]][5]));
    if(once[dest]!==ALL)specific++;
    if(mono[dest]>d)count++;
    if(clean[dest]>d)strict++;
 }
 check(count===115&&strict===436&&specific===96);
 console.log("PASS: 982 chambers, 4760 undirected moves, 491 profiles and path counts.",hist);
 console.log("Unavoidable repeats: flips",count,"contacts",strict,"a fixed triple",specific);
 const c=explore(g,0x1b649b3c6,20);
 check(c.length===4&&c[0].cost[4]===5);
 c.forEach(({e,cost},i)=>{
    check(e===i+17&&cost.slice(0,4).every((x,k)=>x===f.layers[i][k+1]));
    check(cost[1]===cost[5]);
    console.log("Allowed events",e,"contacts / flips / 367 contacts / 367 flips",cost.slice(0,4));
 });
}
const api={make,explore,audit,has,pop,xor,and,ALL};
if(typeof module!=="undefined"&&module.exports){
 module.exports=api;
 if(require.main===module) audit(make(require("./chambers.json")));
}else scope.RouteTest=api;
})(globalThis);
