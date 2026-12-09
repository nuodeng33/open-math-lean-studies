> **Retracted as a claim about MF-25:** this calculation used a non-equivalent normalization. See the [audit and correction](315-normalization-correction-and-retraction.md).

# Exact double-infinity corner support at 10111

For the three rational necessary polynomials Z,W,H17, suppose both b and r have negative valuation over a finite extension of Q_10111, and write their negative valuations as u,v>0. The exposed positive-weight vertices of each Newton polygon are 10111-adic units (verified coefficient by coefficient). All coefficients are integral at 10111. Therefore the smallest term valuation is reached on the face maximizing i·u+j·v, and at least two terms must attain it. There are only two common slopes, u/v=3/2 and u/v=2. This part is exact, not just a scatter of reductions of the original coefficients.

* At slope 3/2, write s=r/b and T=b²/r³. T is a unit; after removing the monomial normalizations, the common initial vanishing imposes [(4T+3)(48T³−32T²−57T+21)]²=0. Its overlap with the initial guard is 4T+3.
* At slope 2, write s=1/r and T=b/r². The common initial vanishing imposes [(6T+1)(15T+4)]²=0 and the guard overlap is 6T+1.

The verifier recomputes all exposed slopes and endpoint unit checks, then the exact QQ face-gcd identities. The full replay rederives the explicit coefficients from the named chart equations. The result is a necessary finite list of directions, not a proof that each direction lifts or that every direction is impossible. Higher jets at the rational directions presently exhibit repeated tangent factors; they must not be read as an even-degree obstruction. Other affine guard points remain.
