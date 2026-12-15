from fractions import Fraction as Q

# Two choices of a PSD mixed Gram at a rank-deficient linear witness.
# W_11=W_22=2 I, W_12=diag(1,0), A=B=I.
def gram(t):
    return [[1,0,1,0],[0,1,0,t],[1,0,1,0],[0,t,0,1]]
Z=[[2,0,1,0],[0,2,0,0],[1,0,2,0],[0,0,0,2]]
def pair(X,Y): return sum(x*y for rr,ss in zip(X,Y) for x,y in zip(rr,ss))
lo,hi=gram(-1),gram(1)
assert lo!=hi and pair(Z,lo)==pair(Z,hi)==10
mid=[[Q(a+b,2) for a,b in zip(rr,ss)] for rr,ss in zip(lo,hi)]
assert pair(Z,mid)==10
# p=4 strict convexity: extremes trace powers 8, midpoint 6.
assert (pair(lo,lo),pair(mid,mid),pair(hi,hi))==(8,6,8)
# A flip in a direction of C=Z_12 with sigma=1 gives
# exactly linear loss 4 and square Frobenius displacement 8.
fl=[[1,0,-1,0],[0,1,0,1],[-1,0,1,0],[0,1,0,1]]
delta=[[a-b for a,b in zip(rr,ss)] for rr,ss in zip(hi,fl)]
assert pair(Z,delta)==4 and pair(delta,delta)==8
print("equal support value, strict convexity obstruction, flip constants 4 and 8")
