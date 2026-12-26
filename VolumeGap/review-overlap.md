# TR-03 | Independent AI source review of Overlap and SimultaneousRank

I found no normalization or quantifier discrepancy in the two reviewed sources. This was a read-only source review against the original TR-03 question and the imported definitions. It did not run Lean or perform an independent kernel replay. The SHA-256 prefixes were F9A64AE61FF8 and 82161A0933C7 respectively.

**Overlap.** For a real rank-$r$ projection with $r\ge2$ $P=UU^\top$ on $r+k$ labels put $p_B=\det P_{BB}$ for $r$-sets. The extension identity yields the overlap sum with coefficient $\binom{|B\cap C|}{j}$. The shell keeps ordered pairs with intersection exactly $j$. The distinction matters, as the whole layer can include closer pairs as well.

For a root sampled with probability $p_B^2/L_r$, sample two independent ordered rows and two independent ordered columns of $U_{B^c}U_B^{-1}$ uniformly with replacement. Repetition gives determinant zero. For a prescribed pair $B,C$ at distance two there are $2!2!=4$ orders. The squared determinant of each corresponding submatrix is $p_C/p_B$ by row replacement at nonsingular $B$. Therefore the unconditional expected square is
$$
  \frac{4}{(rk)^2 L_r}\sum_{|B\cap C|=r-2}p_Bp_C,
$$
exactly meanTwo. The formula has zero contribution from singular roots or singular targets. It also gives zero when $k=1$ and $r\ge2$. Sampling without replacement would use different denominators. This connects the shell expression to the chart interpretation mathematically. The reviewed module states the shell bound itself.

**SimultaneousRank.** Fix $k+m=n$, $1\le d\le m$, $A>0$ and $1<c<3d(k+1)/((k+d)(d+2))$. One strictly positive spectrum, allowed to depend on these parameters, works for every proper nonempty menu budget $j$. It gives $c x_k<y_k$, full-menu equality with $x_k$, and $A y_k<\mathrm{menu}(k,j)$. The continuity argument simultaneously enforces both strict inequalities at one positive shift. The endpoints of the open range for $c$ are not asserted.

The original minimax allows the selector to see the orientation before choosing the subset. The full menu realizes exactly this value. A proper menu must be fixed before the orientation, while the choice inside that menu may depend on the orientation. The adverse permutation may depend on an omitted subset. This is not a claim about one common adverse orientation for every menu.

**Use of StructureCompetition.** The imported TR03.Competition invokes StructureCompetition.FiniteCover and its closed-neighborhood covering criterion for $W$. It identifies each coordinate face's distance in the sup metric with the exact residual and obtains the quantifiers of menu_iff. This feeds menu_all and lower_of_private, the latter used by proper_penalty. The volume-gap inequality itself uses the projection layer and rank-transfer estimates. The additional menu obstruction is distinct from a sharp growth estimate for the original ratio.
