"""The first integral neighbourhood of the singular translation-fixed sextic."""
from flint import nmod_mpoly_ctx
from even_axis_binary_lift import true_rows
from tilted_zero_binary_fixed import Ring, Chart

class Singular(Chart):
 def __init__(self,bits,weak=False,free=False):
  self.K=K=Ring(bits,("a","p","i","j","s")); O,f=true_rows(); val,c,b,a,t,e,l,g,s,k=X=O.gens();o=O.constant(1)
  rem=[O.constant(0)]*16+[o];D=[t,val,c,b,a,-o,o]
  for j in reversed(range(11)):
   for i in range(6):rem[j+i]-=rem[j+6]*D[i]
  f.append(rem[5])
  sub=list(X);sub[0]=a*a+c+val;sub[1]=a*a+a+1+c;sub[2]=1+b;sub[5]=1+e
  sub[6]=e+l;sub[7]=e*(a*a+c)+g
  small=list(X)
  for i in [0,1,2,5,6,7]:small[i]=2*X[i]
  self.fs=[];self.weights=[]
  for row in f:
   h=row.compose(*sub).compose(*small)
   power=min((abs(int(v))&-abs(int(v))).bit_length()-1 for v in h.to_dict().values())
   self.fs.append(h//(2**power));self.weights.append(power)
  A=K.o if weak=="constant" else (1+2*K.A if weak else K.A);P=K.P;J=K.T;S=K.r.gen(4)
  B=P-A-1
  c0=J**2+B**2*(A**2+1)+B*(A**4+A**2+A+1)+A**5+A**4+A**3+A**2+A
  ss=1+S if free else 1+2*S
  self.base=[J,c0,B,A,A**3+A**2+1,K.o,K.o,A*A,ss,A**2+1+K.I+J*K.I*(ss+1)+ss**2+ss]
  self.use=(0,2,4,6,10,1);self.idx=(4,6,7,5,1,9)
  jac=[self.eval([self.fs[j].derivative(i) for i in self.idx],self.base,1) for j in self.use]
  self.M=K.inverse(jac)

 def run(self,n):
  K=self.K;base=self.base[:];rs=self.use
  for level in range(1,n):
   d=self.eval([self.fs[j] for j in rs],base,level+1)
   y=[K.div2(r,level,1) for r in d]
   for j,z in zip(self.idx,K.apply(self.M,y)):base[j]+=z*2**level
  out=self.eval(self.fs,base,n)
  assert all(not out[j] for j in rs)
  return K,out


def main():
 # First reduce the physical rows after six differences enter 2O. These
 # checks prove unconditionally that the two intermediate residue pivots
 # in the normal solve are units, including when the original corner is singular.
 chart=Singular(7,False,True)
 assert chart.weights==[1,1,2,2,2,2,2,1,1,1,2]
 F=nmod_mpoly_ctx.get(chart.fs[0].context().names(),2)
 v,c,b,a,t,e,l,g,s,k=F.gens()
 def reduce(f):return F.from_dict({m:int(val)%2 for m,val in f.to_dict().items()})
 initial=list(map(reduce,chart.fs))
 x=list(F.gens())
 assert initial[0]==t+a**3+a**2+1 and initial[2]==l+1
 x[4]=a**3+a*a+1;x[6]=F.constant(1)
 assert initial[4].compose(*x)==g+a*a
 x[7]=a*a
 assert initial[6].compose(*x)==e+1
 x[5]=F.constant(1)
 assert initial[7].compose(*x)==(s+1)**2
 assert initial[10].compose(*x)==v*v+c+b*b*(a*a+1)+b*(a**4+a*a+a+1)+a**5+a**4+a**3+a*a+a
 x[8]=F.constant(1)
 assert initial[1].compose(*x)==(b+a+1)*(k+a*a+1)+1

 K,vals=chart.run(4)
 A=K.A; S=K.r.gen(4); square=(A-1)**2
 assert K.div2(vals[3],1,1)==K.norm(A**8+S+1,1)
 assert K.div2(vals[5],1,1)==K.norm(A**8*S+A**8+A*A,1)
 assert K.norm(vals[7],1)==K.norm(S*S,1)
 # Separate the now integral S=(s-1)/2 and test the leading residues both
 # before and after restricting a to 1. In odd ramification the omitted
 # (a-1)^2/2 terms vanish in the residue field.
 K,vals=Singular(7,False,False).run(4)
 for j in (3,5):
  p=K.div2(vals[j],1,1)
  assert p==K.norm((K.A-1)**8 if j==3 else K.A**8+K.A**2,1)
 K,vals=Singular(7,"constant",False).run(4)
 Q=K.r.gen(4)
 assert K.div2(vals[3],2,1)==Q
 assert K.div2(vals[5],2,1)==Q+1
 print("No odd-ramified point has all six singular normal coordinates in 2O.")


if __name__=="__main__":
 main()
