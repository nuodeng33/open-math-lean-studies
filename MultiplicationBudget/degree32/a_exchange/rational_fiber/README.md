# A rational fiber with both signs of K

The five polynomial rows in [system.ms](system.ms) are one rational instance of the centered, unordered square16 model through the degree-six residual, with quartic heads $a=2$ and $b=0$. The sixth row is $vKuwlg=1$, which restricts the five coordinates to the torus. Here $v$ is the auxiliary inverse of that product. The rows constitute the explicit input to this replay.

The [univariate representation](rur.txt) uses $K$ as the primitive coordinate. Its integer eliminant has degree 132 and is squarefree. Each of its roots supplies one point because the coordinate denominator is a nonzero constant times the derivative, which is invertible at every root. The verifier clears these denominators and checks all six input equations by divisibility in the integer polynomial ring. It then isolates the roots with Arb. There are six positive real roots, 18 negative real roots, and 108 nonreal roots.

With Python 3 and `python-flint==0.9.0`, run `python verify.py` in this directory. This checks the 132 represented points and their signs for the supplied system. Determining a generic degree additionally requires an upper bound. Testing a full degree-32 target additionally requires the degree-five and degree-three constraints.
