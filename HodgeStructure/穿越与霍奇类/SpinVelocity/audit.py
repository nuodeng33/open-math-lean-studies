"""Elementary checks for the valuation estimates; no geometry verification."""
def size(d):
    return sum(d-5*i for i in range(d//5+1))
def q(d):
    return min((d-25)//11,(d-1)//11-2)
assert size(8)==11 and size(11)==18
assert 42-(size(8)-1+21)==11 and 42-(size(11)-1+21)==4
assert size(11)-10==8
for d in range(124,2000):
    assert q(d)*11+24 < d and (q(d)+2)*11 < d
    assert (q(d)+1)*11+24 >=d or (q(d)+3)*11 >= d
assert q(124)==9 and q(124)*8+2==74
assert len({8*2%50,10*2%50,0})==3
print("auxiliary sections",size(8),size(11))
print("minimum ramification outside generically unramified residual at d=124",8*q(124)+2)
