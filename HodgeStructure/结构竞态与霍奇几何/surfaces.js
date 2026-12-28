// Verification of the finite necessary conditions in the four-coordinate example.
// All inequalities are integral. Rank is computed by cross multiplication over Z.
// This test ONLY checks support types and linear compatibility, not Chow topology.
"use strict";
const assert=require("node:assert/strict");
const edges=["12","13","14","23","24","34"], all=63;
const pop=x=>x.toString(2).replaceAll("0","").length;
const rot=edges.map(e=>edges.indexOf([...e].map(i=>Number(i)%4+1).sort().join("")));
const rotate=a=>edges.reduce((z,_,i)=>z|(((a>>i)&1)<<rot[i]),0);
function admissible(a){
  const nbr=[0,0,0,0];
  for(let i=0;i<6;i++)if((a>>i)&1){
    const u=Number(edges[i][0])-1, v=Number(edges[i][1])-1;
    nbr[u]|=1<<v; nbr[v]|=1<<u;
  }
  for(let i=0;i<4;i++)for(let j=0;j<i;j++)if(nbr[i]&&nbr[j]&&!(nbr[i]&(1<<j))&&nbr[i]!==nbr[j])return false;
  return a>0;
}
function rank(vs){
  let M=vs.map(v=>v.slice()),r=0;
  for(let i=0;i<6 && r<M.length;i++){
    let a=r;
    while(a<M.length && !M[a][i])a++;
    if(a===M.length)continue;
    [M[a],M[r]]=[M[r],M[a]];
    for(let b=r+1;b<M.length;b++)if(M[b][i]){
      const h=M[b][i], z=M[r][i];
      for(let l=i;l<6;l++){
        M[b][l]=z*M[b][l]-h*M[r][l];
        assert(Number.isSafeInteger(M[b][l]));
      }
    }
    r++;
  }
  return r;
}
const one=Array(6).fill(1);
function allUsed(vs){
  const r=rank(vs); if(rank(vs.concat([one]))!==r)return false;
  // A coefficient is forced to 0 iff removing its vector decreases rank
  // and the other vectors still span the target. A rational affine space
  // cannot be covered by finitely many proper coordinate hyperplanes.
  for(let i=0;i<vs.length;i++){
    const ws=vs.filter((_,j)=>j!==i);
    if(rank(ws)<r && rank(ws.concat([one]))<r)return false;
  }
  return true;
}
function check(j,k){
  const catalogue=[];
  function add(v,left,mask){
    if(v.length===6){
      if(admissible(mask) && (pop(mask)>1||v.reduce((s,x)=>s+x,0)===1))catalogue.push({v,mask});
      return;
    }
    for(let i=0;i<=left;i++)add([...v,i],left-i,mask|(Number(i>0)<<v.length));
  }
  add([],k,0);
  const families=new Map();
  function visit(lo,a,z){
    if(z===all&&allUsed(a.map(x=>x.v))){
      const parts=[...new Set(a.map(x=>x.mask))].sort((x,y)=>x-y);
      families.set(parts.join(","),parts);
    }
    if(a.length===j||pop(z)+(j-a.length)*k<6)return;
    for(let i=lo;i<catalogue.length;i++)visit(i,a.concat([catalogue[i]]),z|catalogue[i].mask);
  }
  visit(0,[],0);
  function label(P){
    if(j===2){
      assert(P.length===2 && !(P[0]&P[1]));
      return P;
    }
    if(j===3){
      const t=P.find(p=>pop(p)===3);
      if(t){
        assert(P.every(x=>(x&t)===x || !(x&t)));
        return [t,all^t].sort((x,y)=>x-y);
      }
      assert(P.length===3 && P.every(x=>pop(x)===2)); return P;
    }
    assert(P.reduce((s,x)=>s+pop(x),0)===6);
    const singles=P.filter(x=>pop(x)===1);
    if(singles.length===2 && admissible(singles[0]|singles[1]))
      return P.filter(x=>pop(x)===2).concat([singles[0]|singles[1]]).sort((x,y)=>x-y);
    return P;
  }
  const states=[...families.values()];
  const labels=new Set();let transitions=0;
  for(const P of states){
    const l=label(P);labels.add(l.join(","));
    assert.notEqual(l.join(","),l.map(rotate).sort((x,y)=>x-y).join(","));
    for(const Q of states)if(Q.every(q=>P.some(p=>(q&p)===q))){
      // Necessary refinement of grouped supports under limits.
      transitions++;
      assert.deepEqual(label(Q),l);
    }
  }
  console.log({j,k,availableVectors:catalogue.length,feasibleSupportSets:states.length,labels:labels.size,refinementTests:transitions});
}
for(const [j,k] of [[2,5],[3,3],[4,2]])check(j,k);
console.log("PASS: refinement preserves each finite label; no invariant label.");
