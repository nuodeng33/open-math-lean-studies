// Signed first-absorption criteria and paired-stream complexity reductions: finite replay.
function replay(){
  let seed=0x71ca3e19;
  const rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n};
  const L={k:"L"}, N={k:"N"}, R=a=>({k:"R",a});
  function active(e,bits){return e.k==="R"?!bits[e.a]:e.k==="S"?!!bits[e.a]:false}
  function events(U,V){let j=0;const a=U.map(e=>e.k==="L"?{k:"S",a:V[j++]}:e);if(j!==V.length)throw Error("length");return a}
  const flip=e=>+(e.k==="L"||e.k==="N"||e.k==="S");
  function direct(U,V,bits,center){
    let q=events(U,V),x=+center;
    for(let i=q.length-1;i>=0;i--){const e=q[i];x=active(e,bits)?1:x^flip(e)}
    return x;
  }
  function summary(q,bits,initial=0,lf=1){
    let p=initial, hit=false, bad=false, total=0;
    for(let e of q){
      if(!hit&&active(e,bits)){hit=true;bad=!!p}
      let f=e.k==="S"?lf:flip(e);p^=f;total^=f;
    }return {hit,bad,flip:total};
  }
  function cut(U,V){
    let seen=new Set(),j=0,i=0,cover=false;
    for(;i<U.length;i++){
      const x=U[i];if(x.k==="N")continue;
      const side=x.k==="L"?"S":"R",a=x.k==="L"?V[j++]:x.a;
      if(seen.has((side==="S"?"R":"S")+a)){i++;cover=true;break}
      seen.add(side+a);
    }
    return {u:U.slice(0,i),v:V.slice(0,j),cover};
  }
  function firstCriterion(U,V,center,a){
    // Exact signed-event reachability criterion even for arbitrary negations.
    let seen=new Set(),p=0;
    for(const e of events(U,V)){
      if(e.k!=="N"){
        const s=e.k+e.a,t=(e.k==="R"?"S":"R")+e.a;
        if(!seen.has(s)){
          if(p)return false;
          if(seen.has(t))return true;
          seen.add(s);
        }
      }p^=flip(e);
    }
    // If no complementary pair, all failures fix a consistent assignment.
    for(let b=0;b<(1<<a);b++){
      const bits=Array.from({length:a},(_,i)=>(b>>i)&1);
      if([...seen].some(s=>s[0]==="R"?!bits[+s.slice(1)]:bits[+s.slice(1)]))continue;
      if((+center(bits)^p)!==1)return false;
    }
    return true;
  }
  function paritySchedule(U,a,b){
    let r=0,n=0;
    for(const e of U){if(e.k==="N")n^=1;if(e.k==="L"){if(n!==((a&r)^b))return false;r^=1}}
    return true;
  }
  let exactCriteria=0,valuationChecks=0,linearCriteria=0,linearValuations=0,covered=0,tauts=0;
  for(let t=0;t<1800;t++){
    let a=1+rnd(6),U=[],V=[];
    for(let i=0,n=1+rnd(35);i<n;i++){
      let ty=rnd(t%3===0?3:2);
      if(ty===0){U.push(L);V.push(rnd(a))}
      else if(ty===1)U.push(R(rnd(a)));
      else U.push(N);
    }
    let x=rnd(a),y=rnd(a),mode=rnd(4);
    let center=b=>mode===0?true:mode===1?!!b[x]:mode===2?!b[x]||!!b[y]:false;
    let all=true,points=[];
    for(let z=0;z<(1<<a);z++){
      let b=Array.from({length:a},(_,i)=>(z>>i)&1);
      let v=direct(U,V,b,center(b));all=all&&v===1;points.push({b,v});valuationChecks++;
    }
    if(firstCriterion(U,V,center,a)!==all)throw Error("exact signed reachability criterion");
    exactCriteria++;if(all)tauts++;
    let sched=null;
    for(let p of [0,1])for(let q of [0,1])if(paritySchedule(U,p,q))sched=[p,q];
    if(!sched)continue;
    const [p,q]=sched,C=cut(U,V);
    if(C.cover)covered++;
    let cond=true;
    for(let {b,v} of points){
      let s=summary(C.u,b),w=summary(C.v.map(a=>({k:"S",a})),b,q,1^p);
      let total=summary(U,b).flip;
      let good=!s.bad&&!w.bad&&(C.cover?(s.hit||w.hit):(s.hit||w.hit||((+center(b)^total)===1)));
      if(good&&v!==1)throw Error("sufficiency");
      cond=cond&&good;linearValuations++;
    }
    if(cond!==all)throw Error("independent summaries tautology equivalence");
    linearCriteria++;
  }
  // SLP summaries on a word of length 3*2^180, without expansion.
  function cat(a,b){return {n:a.n+b.n,f:a.f^b.f,hit:a.hit||b.hit,bad:a.hit?a.bad:b.hit?!!(+b.bad^a.f):false}}
  const unit=(hit,f)=>({n:1n,hit,f,bad:false});
  let giant=0;
  for(let a of [0,1])for(let b of [0,1]){
    let u=cat(unit(!a,0),cat(unit(false,1),unit(false,1)));
    let v=cat(unit(!!b,1),unit(!!b,1));
    for(let i=0;i<180;i++){u=cat(u,u);v=cat(v,v)}
    if(u.n!==3n*(1n<<180n)||v.n!==2n*(1n<<180n)||u.bad||v.bad||u.f!==0)throw Error("large summaries");
    giant++;
  }
  // Subset-sum stream core construction. Small cases explicit.
  let ssCases=0,targets=0,parityChecks=0;
  for(let i=0;i<250;i++){
    let n=1+rnd(7),w=Array.from({length:n},()=>rnd(10)),s=w.reduce((a,b)=>a+b,0),W=s+1;
    let core="1",partial=0;
    for(let x of w){core+= "0".repeat(W+x-partial-1)+core;partial+=x}
    const sums=[0];for(let x of w){let old=[...sums];sums.push(...old.map(y=>x+y))}
    let expected=sums.map(y=>"0".repeat(y)+"1"+"0".repeat(s-y)).join("");
    if(core!==expected||core.length!==W*2**n)throw Error("subset sum core");
    for(let t=0;t<=s;t++){
      const T=("0".repeat(t)+"1"+"0".repeat(s-t)).repeat(2**n);
      let hits=0;
      for(let j=0;j<T.length;j++)hits+=+(T[j]==="1"&&core[j]==="1");
      if(hits!==sums.filter(y=>y===t).length)throw Error("overlap");
      for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
        let parity=0;
        for(let j=0;j<T.length;j++){let x=+T[j],y=+core[j];parity^=a^(b&x)^(c&y)^(x&y)}
        if(parity!==(hits&1))throw Error("parity affine correction");parityChecks++;
      }
      targets++;
    }ssCases++;
  }
  // Check the biclique condition iff equality of tags, and rectangle iff XOR factorization,
  // over all 3x3 relations; an induced three-edge rectangle witnesses non-biclique.
  let relations=0,rectTables=0;
  for(let mask=0;mask<512;mask++){
    const g=(i,j)=>(mask>>(3*i+j))&1;
    let bad=false;
    for(let i=0;i<3;i++)for(let ii=i+1;ii<3;ii++)for(let j=0;j<3;j++)for(let jj=j+1;jj<3;jj++)if(g(i,j)+g(i,jj)+g(ii,j)+g(ii,jj)===3)bad=true;
    let labels=[-1,-1,-1,-1,-1,-1],next=0;
    for(let z=0;z<6;z++)if(labels[z]===-1){
      let todo=[z];labels[z]=next;
      while(todo.length){let t=todo.pop();for(let k=0;k<6;k++){if((t<3)===(k<3))continue;if(!g(Math.min(t,k),Math.max(t,k)-3))continue;if(labels[k]===-1){labels[k]=next;todo.push(k)}}}
      next++;
    }
    let biclique=true;for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(g(i,j)!==+(labels[i]===labels[3+j]))biclique=false;
    if(biclique===bad)throw Error("P4 characterization");relations++;
  }
  for(let mask=0;mask<512;mask++){
    let f=(i,j)=>(mask>>(3*i+j))&1,rectangle=true;
    for(let i=0;i<3;i++)for(let ii=i+1;ii<3;ii++)for(let j=0;j<3;j++)for(let jj=j+1;jj<3;jj++)if(f(i,j)^f(i,jj)^f(ii,j)^f(ii,jj))rectangle=false;
    let a=[0,1,2].map(i=>f(i,0)),b=[0,1,2].map(j=>f(0,j)^f(0,0)),factor=true;
    for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(f(i,j)!==(a[i]^b[j]))factor=false;
    if(factor!==rectangle)throw Error("rectangle factorization");rectTables++;
  }
  return {exactCriteria,valuationChecks,linearCriteria,linearValuations,covered,tauts,giant,giantSpineLength:(3n*(1n<<180n)).toString(),ssCases,targets,parityChecks,relations,rectTables,scope:"Finite Boolean and exact compressed-summary tests. No actual PA proof-file generation, Lean, or external review."};
}
console.log(JSON.stringify(replay(),null,2));
