function verifyTriples() {
  const rot=(s,j)=>s.slice(j)+s.slice(0,j);
  const idx=n=>Array.from({length:n},(_,i)=>i);
  const canon=s=>idx(s.length).map(i=>rot(s,i)).sort()[0];
  const fail=x=>{throw Error(JSON.stringify(x))};
  const words=['000111','001011','001101','010101'];
  const letters=['-a--b-','------','--cdef','-g'];
  const psi=new Set(['000111','001011','010101']);
  const phi=new Set(['00X11','0110X','010X1']);
  const endpoints=[];
  for(let t=0;t<4;t++) for(let i=0;i<letters[t].length;i++){
    const w=words[t], ch=w[i]===w[(i+1)%6]?w[i]:'X';
    const raw=i===5?ch+w.slice(1,5):w.slice(0,i)+ch+w.slice(i+2);
    const v=canon(raw), q=idx(5).find(j=>rot(raw,j)===v);
    let E=0;
    for(const color of '01'){
      const r=idx(6).filter(j=>w[j]===color);
      let u=r.filter(j=>j<=i).length-1;
      if(u<0)u=2;
      const m=r[u]-Number(r[u]>i);
      const list=idx(5).filter(j=>raw[j]===color||raw[j]==='X');
      const sizes=list.map((x,j)=>(list[(j+1)%list.length]+5-x)%5).join('');
      const anchor=list.find((x,j)=>rot(sizes,j)===canon(sizes));
      E^=(u+Number(anchor<m)+Number(anchor<q))%2;
    }
    if(E!==(Number(psi.has(w))^Number(phi.has(v))))fail([w,i,E]);
    endpoints.push({w,i,v,q,E,g:letters[t][i]});
  }
  const tree=new Set([words[0]]);
  for(let z=0;z<20;z++) for(const e of endpoints)
    if(e.g==='-' && (tree.has(e.w)||tree.has(e.v))){tree.add(e.w);tree.add(e.v)}
  if(tree.size!==14||endpoints.filter(x=>x.g==='-').length!==13)fail('tree');
  function edge(x,i){
    for(let r=0;r<6;r++){
      const e=endpoints.find(t=>t.w===rot(x,r)&&t.i===(i+6-r)%6);
      if(!e)continue;
      const j=r-Number(r>i)+e.q;
      return {e,r,d:-Math.floor(j/5),pos:j%5};
    }
    fail([x,i]);
  }
  let marked=0;
  for(let m=0;m<64;m++){
    const x=m.toString(2).padStart(6,'0');
    if(x.split("1").length!==4) continue;
    for(let i=0;i<6;i++){
      const {e,r}=edge(x,i);
      const colors=[...x];
      const where=j=>j===5&&i===5?0:j-Number(j>i);
      const raw=Array.from({length:5},()=>new Set());
      colors.forEach((c,j)=>raw[where(j)].add(c));
      const lower=raw.map(ss=>ss.size===1?[...ss][0]:"X").join("");
      if(e.w!==rot(x,r)||e.v!==canon(lower))fail([x,i]);
      if((Number(psi.has(e.w))^Number(phi.has(e.v)))!==e.E)fail([x,i]);
      marked++;
    }
  }
  if(marked!==120)fail("marked");
  const results={};
  for(const w of ['00011','00101','11100','11010']){
    const c=w[4], [u,v]=idx(5).filter(i=>w[i]===c);
    const moves=idx(5).map(i=>{
      const x=w.slice(0,i+1)+c+w.slice(i+1);
      const s=edge(x,i),t=edge(x,i+1);
      let pow=(s.r-t.r)/2;
      if(pow!==0&&s.e.w!=='010101')fail([x,i]);
      const mid=(pow<0?'T':'t').repeat(Math.abs(pow));
      const path=(s.e.g.toUpperCase()+mid+t.e.g).replaceAll('-','');
      return {s,t,path,h:s.d-t.d};
    });
    function product(arr){
      for(let i=0;i<arr.length;i++){
        const x=arr[i].t,y=arr[(i+1)%arr.length].s;
        if(x.e.v!==y.e.v||x.pos!==y.pos)fail([w,i]);
      }
      return [arr.map(t=>t.path).join(''),arr.reduce((s,t)=>s+t.h,0)];
    }
    results[w]=[product(moves.slice(u,v)),
                product(moves.slice(v).concat(moves.slice(0,u)))];
  }
  const expected={'00011':[['b',0],['BEf',0]],'00101':[['Cd',0],['gc',0]],
                  '11100':[['a',0],['ADe',0]],'11010':[['F',1],['Gtt',-1]]};
  if(JSON.stringify(results)!==JSON.stringify(expected))fail(results);
  return {incidences:endpoints.length,vertices:tree.size,marked,results};
}
console.log(JSON.stringify(verifyTriples()));
