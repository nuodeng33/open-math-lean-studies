from flint import fmpq_poly,fmpq
x=fmpq_poly([0,1])
q1=144*x*x+18*x-1
q2=4320*x**3+684*x*x-12*x-1
assert not q2%q1
assert not q1(fmpq(1,24)) and not q1(fmpq(-1,6))
# For t<1/2, a=t,y=2t the high19/high18 sum forces B=3A/16,
# their difference yields q1(A), and high15 reduces to q2(A).
s=160*(3*x/16)-144*x*x-1
assert not s(fmpq(1,24)) and s(fmpq(-1,6))==-10
assert fmpq(25,486)*fmpq(2916,5)==30
print('tie family roots A=1/24,-1/6; s0 anomalous only at 1/24 with B=1/128')
print('other equality a=1/2<t imposes H15 value 30 instead of 20')
