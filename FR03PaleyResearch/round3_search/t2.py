
import numpy as np
from lib3 import *
for p in [200017, 177841, 100049, 562349]:
    ln=next(q for q in range(2,1000) if pow(q,(p-1)//2,p)!=1); print('p',p,'least nonres',ln)
# sup_theta f_L vs rho(I): symbol on fine grid
for p in [33049, 100049, 515761]:
    c=legendre(p)
    for a in (0.55,0.65):
        L=int(round(p**a)); h=np.arange(1,L); n=1<<int(np.ceil(np.log2(16*L)))
        arr=np.zeros(n); arr[h]=c[h]; f=2*np.real(np.fft.fft(arr))  # f(theta)=sum_{0<|h|<L} chi(h) e(h theta), chi even
        lm,lmin=toeplitz_extremes(c,L)
        print(p,a,'rho_max %.3f  sup f/sqrt p %.3f | rho_min %.3f inf f %.3f'%(lm/p**.5,f.max()/p**.5,-lmin/p**.5,-f.min()/p**.5))
