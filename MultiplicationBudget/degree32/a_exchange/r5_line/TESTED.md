# Verification results

Tested with Python 3.12, python-flint 0.9.0 and NumPy 2.3.5.

| Check | Observed result |
|---|---|
| Coefficient records | 1,535 distinct parameter values |
| Simultaneous interpolation | Graph bidegree (1228,132), denominator degree 511, moment rank 1228 |
| Directional numerator | Bidegree (1226,131), extra denominator one |
| Norm evaluations | 481 acceptable scalar resultant ratios |
| Whole-line norm | Square of a degree-27 polynomial, value 26071 at zero |
| Local geometry | Three closed points of degrees 2,12,13, all smooth with order-two zeros |
| Native equations | 202,620 distinct simple geometric points, all coefficient records checked |
| Boundary charts | Three points and one point, all transverse |
| Gfan 0.7 support volumes | 136, 1398, 238 |

The graph/local replay took 7.19 s. The separate native replay took 83.26 s.
