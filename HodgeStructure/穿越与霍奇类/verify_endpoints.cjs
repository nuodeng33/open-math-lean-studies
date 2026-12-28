function inspect(p, atZero) {
  for (let h=1; h<=4; ++h) {
    const n=p**h-1, F=[1n];
    for(let i=1;i<=n/2;++i) F.push(F[i-1]*BigInt(i));
    for(let j=0; j*(atZero ? 5 : 6)<=n; ++j) {
      const a=atZero ? (n-5*j)/6 : (n-6*j)/5;
      const b=atZero ? (n-j)/5 : (n-a)/5;
      const d=(n-b)/6;
      const valid=[a,b,d].every(v=>Number.isInteger(v) && v>=0);
      const congruent=atZero ? (j+4*n)%30===0 : (j+9*n)%25===0;
      if(valid!==congruent) throw Error('congruence');
      if(!valid) continue;
      const div=F[j]*F[a]*F[b]*F[d];
      let C=F[n/2]/div;
      if(C*div!==F[n/2]) throw Error('factorial');
      let v=0;
      while(C%BigInt(p)===0n) {++v; C/=BigInt(p);}
      if(v<h-1) throw Error('low valuation');
      if(v===h-1) {
        const A=atZero ? (4*n+j)/30 : (9*n+j)/25;
        if(!Number.isInteger(A) || j>=(atZero?4:9)*(n+1)) throw Error('bound');
        return [h,j,A];
      }
    }
  }
  throw Error('height');
}
for(let p=7; p<149; ++p) {
  if(Array.from({length:p-2},(_,i)=>i+2).some(k=>p%k===0)) continue;
  console.log(p,...inspect(p,false),...inspect(p,true));
}
