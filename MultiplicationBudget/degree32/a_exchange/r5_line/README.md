# A square norm on an entire finite-field residual line

Over $k=\mathbb F_{65521}$, for the supplied coefficients and fixed $a=2$, the fourth-exchange norm of $K$ in the centered square16 (A) chart is a polynomial square in $k(s)$. Its square root has degree 27. The 27 geometric zeros are **27 individual double zeros of $K$**. Each occurs at $b=\infty$ on a smooth branch, unramified over the residual line. Over $k$ they form three closed points of degrees 2, 12 and 13.

The target is $S(x)^2+R(x)$ with the ascending coefficient lists in `specification.json`. The variable $b$ is the linear coefficient in $y=x^4+a x^2+b x$. The parameter $s$ is the native degree-five residual, with the prescribed fifth coefficient changed from $R_5$ to $R_5-s$. The element $K$ is the square of the twelfth-degree coefficient of the final operand half-difference. The result concerns the horizontal algebra over this finite field, including all values of $s$ as a rational function. The real and characteristic-zero generic parity questions remain open.

## Run

Use Python 3.10 or later with NumPy and python-flint. The tested arithmetic library was python-flint 0.9.0. From this directory run:

```sh
python -m pip install -r requirements.txt
python -B verify.py
python -B verify_native.py
```

Both scripts only read local files and print their results. They require neither a network connection nor an external polynomial solver after dependencies are installed. Scripts reject optimized Python execution because the certificate checks use assertions.

The first command-line verifier reconstructs the graph and directional numerator from the coefficient records. The second independently checks every record on its native algebra. The mixed-volume and boundary arguments entering the global degree bounds are described in [the degree note](DEGREE-BOUNDS.md). The core verifier uses those bounds as inputs. An optional Gfan command checks the mixed volumes of the supplied support lists.

## Data and provenance

Each uncompressed binary file is a row-major array of little-endian unsigned 16-bit integers. All field elements are their residues from 0 to 65520. The same 1,535 sorted, distinct $b$ values occur in both files.

| File | Words per row | Layout after the first word $b$ |
|---|---:|---|
| `coefficient-samples.u16` | 265 | 132 coefficients of $C_b(z)$ (its leading one is implicit), then 132 coefficients of $M_b(z)$ |
| `native-points.u16` | 529 | Four arrays of length 132 for $h(c_5)$ (leading one implicit), $c_6$, $K$ and $V$ |

Polynomial coefficients are in ascending degree. In $A_b=k[c_5]/h$ let $r$ denote the recovered degree-five residual. Then $C_b(z)=\operatorname{Norm}_{A_b}(z-r)$, and $M_b(z)=C_b(z)\operatorname{Tr}_{A_b}(K/(z-r))$. The coordinate polynomials in the second file are representatives of degree below 132 in $c_5$. The source calculation reconstructed them from archived moving-$c_5$ evaluations with rational interpolation and 16 held-out values per regular $b$. One archived fiber at $b=16312$ had degree 131 and was omitted. No conclusion here relies on that omitted fiber.

`native_model.py` spells out the six prefix and residual equations in eight coordinates $(a,b,c_6,c_5,K,V,Kk,K^2q_4)$. With $a,b$ fixed the last two coordinates are recovered by linear solves on each complete squarefree algebra. The verifier checks the required denominators, all six polynomial identities, a unit determinant for their six-variable Jacobian, and the native value of $r$. Newton sums give all characteristic coefficients. Since $C_b$ is squarefree and has degree 132, the identity $M_b(r)=C_b'(r)K$ uniquely determines the degree-at-most-131 directional polynomial.

## Whole-line calculation

Let $D(b)$ be the monic degree-511 denominator and $F=D C$, with $C$ the monic characteristic polynomial over $k(b)$. The verifier interpolates all coefficients of $F$ and $G=D M_K$, checks all sampled values again, and finds $\deg_bF=1228$, $\deg_sF=132$, $\deg_bG=1226$ and $\deg_sG=131$. The $s$-coefficient tuple of $F$ is primitive. A finite-field moment matrix has rank 1228, showing that every possible denominator at the stated graph degree bound is a polynomial multiple of $D$. The directional degree bound and all 1,535 values similarly identify $G$, with no extra denominator. On the generically separable graph $K=G/F_s$.

For generic $s$, compare the resultants in $b$ of the **monic normalization** of $F(b,s)$ with $G$ and $F_s$. Writing $A(s)=[b^{1228}]F$, the ratio is $37573 A(s)^2$ at each of 481 regular scalar values. The true norm has numerator and denominator degrees at most 238. A polynomial of degree 54 agreeing at 481 such values therefore gives an identity in $k(s)$. The script obtains $H=A/5965$, checks $H^2=37573 A^2$, factors $H$ and verifies $H(0)^2=26071$.

For each factor $m$ it computes gcds in $(k[s]/m)[b]$. The specialized $F$ has degree 1227 and has no common finite root with $G$, $F_s$ or $F_b$. In $t=1/b$, set $\mathcal F=t^{1228}F(1/t,s)$ and $\mathcal G=t^{1226}G(1/t,s)$. At $t=0$, $\mathcal F_s$, $\mathcal F_t$ and $\mathcal G$ are units. Hence each closed point is smooth and $K=t^2\mathcal G/\mathcal F_s$ has order exactly two. This separates the single double zero on each geometric branch from a pair of distinct simple zeros.

## Validation reference

The reference runs reported 1,535 records, rank 1228, 481 regular resultants, factor degrees 2, 12 and 13, and 202,620 simple native points. Interpolation and local tests took about 7 seconds, and the optional exhaustive native replay took about 83 seconds on the test machine. Runtime varies by machine. SHA-256 checksums for the complete package are in `SHA256SUMS`.
