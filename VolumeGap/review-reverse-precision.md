# Independent AI review of the reverse precision comparison

On 2026-12-26 I read the eleven Reverse modules in Lean/TR03, against the supplied TR-03.md and the original definitions in Model, Spectrum and Schur. I checked the scalar shift dependencies separately. I did not use the companion proof note or run the compiler for this review.

**Assessment.** I found no mathematical or model discrepancy in the implication $R_{2r,r}\le672R_{n,k}$ for $r\ge1,\ k+r=n,\ n\ge2r$.

* The construction takes reciprocal eigenvalues of the balanced input, retains the largest $\lfloor3r/2\rfloor$ of them, adds the strictly positive floor $\delta=ru/n$ with $u$ the next entry, and reciprocates again. It need not preserve the input as an exact subspectrum. The chosen output spectrum is independent of both orientations and of all subsets.
* In the strict dimension case the inverse-trace barrier advances by $1/(7n)$ for each of $2r$ deletions from the shifted complementary projection. The retained dimension is positive throughout and the final margin is $2r/(7n)-r/(4n)=r/(28n)$. Transferring the Gram estimate to the deleted rows gives the required lower bound on the selected block. The Gram swap permits singular factors. The floor covers the unretained precision coordinates.
* A maximizing full orientation comes first. Its block determines a balanced orientation, which may depend on it. The balanced minimum supplies a subset only after that orientation is fixed. Restriction and inverse order give $(r/(28n))x_k\le x_r$ with the indicated full and balanced spectra.
* The scalar tail comparison uses slack $g=\lfloor3r/2\rfloor+1-r$ with $r\le2g$. The factors $3$ and $4$ give the consecutive elementary-ratio bound $12$, and $n(r+1)\le2r(k+1)$ supplies $n y_r\le24r y_k$. All denominators are positive. The resulting factor is $24\cdot28=672$. The equality case $n=2r$ uses the original input. The supremum step needs no maximizing spectrum.

The conclusion is a dimension comparison. It transfers balanced estimates but does not determine their growth in $r$. This is an AI-assisted mathematical source review and carries no external peer-review or novelty claim.
