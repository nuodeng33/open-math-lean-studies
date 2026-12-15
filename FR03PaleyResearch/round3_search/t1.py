
import numpy as np
from lib3 import *
p=20021; c=legendre(p); H=2000
print(toeplitz_extremes(c,H)); K=Kernel(c); print(K.top(np.arange(H))[0], K.top(np.arange(H),which='SA')[0])
