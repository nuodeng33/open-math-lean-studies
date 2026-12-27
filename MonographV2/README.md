# Structural Competition in Computation · Lean 4.37.1

This directory contains incremental proof checkpoints for the [first edition](https://doi.org/10.5281/zenodo.25578336). The second edition remains in preparation. These checkpoints share the pinned sources in [Monograph](../Monograph) and [StructureCompetition/Lean](../StructureCompetition/Lean).

## Evidence by chapter

| Chapter | Scope |
| --- | --- |
| [1 · Normalization and elimination](EditionOne/Chapter01/sources.json) | Three final modules on products, echelon degrees and finite rational families |
| [2 · Stationary points](EditionOne/Chapter02/sources.json) | Original signed rational samples, the affine count and audit entries |
| [3 · Original finite equations](TransferIndex/README.md) | Coefficient-by-coefficient comparison for 265 historical systems and 61 uses in the ninth- and tenth-coefficient arguments |
| [3 · Additional residue equations](ExtraIndex/README.md) | In 36 further historical systems, the 544 rows agree with the original generators. The shared family duplicates two individual targets. The [ledger](ExtraIndex/Index.json) records both proofs of each. |
| [3 · Finite fields](Finite/README.md) | Systems 000, 010, 151, 220, 235 and 272 over the field of 31 elements, each using its original generators |
| [3 · Finite-field candidates](FiniteJobs/README.md) | Reconstruct systems 002, 234, 236, 249 and 275 from the original input. The source inventory alone proves no unit-ideal claim. |
| [3 · Independent finite-field builds](FiniteReceipts/README.md) | Systems 002, 234, 236, 249 and 275 over the field of 31 elements, with their original equations, proof sources, compiler transcripts, kernel logs and declaration records. |
| [3 · Five tied systems](TiedBigJobs/README.md) | The [common list](TiedBigJobs/Lean/TiedBig/Words.lean) records systems 002, 003, 020, 028 and 041 with the same encoding. The [Linux job](tied_linux.sh) checks the conversion of all 57 rows and rebuilds the five ideal memberships together. |
| [3 · Larger finite systems](LargeJobs/README.md) | Candidate programs for 003, 252 and the four claims for 193. The input checks alone do not establish those claims. |
| [3 · System 193, original equations](Short193Receipts/README.md) | The [98-module proof](Short193/README.md) passed 25 kernel batches. Its [six conclusions](Short193/Lean/NW193T/Final.lean) include all four coordinate memberships in the ideal of the first eleven equations. |
| [3 · Proof partitions](SplitJobs/README.md) | For large jobs the driver can split proofs between declarations and reconstruct the original source before checking returned evidence. |
| [3 · Further finite systems](WideJobs/README.md) | Six additional systems including the five claims for 177. The candidate inventory checks the original equations and restores each exact source. |
| [3 · Verified eliminations](WideReceipts/README.md) | The [index](WideReceipts/Index.json) lists completed cases among the six additional systems. Only the recorded claims over the original equations are included. |
| [3 · Larger certificates](LargeReceipts/README.md) | The [receipt index](LargeReceipts/Index.json) includes the original balanced system 003. Its 147 modules have an independent kernel replay. |
| [3 · First eleven equations](LinkedEnds/README.md) | Input checks for the reductions of systems 177 and 193 compare the generators with the original coefficients. For 177 the [verified implication](LinkedReceipts/README.md) forces coordinates 0, 1, 7, 9 and 10 to vanish in every commutative algebra over $\mathbb{Z}/10007$. The [short proof of 193](Short193Receipts/Index.json) forces coordinates 10, 9, 8 and 7 to vanish in every commutative algebra over $\mathbb{Z}/31$. |
| [3 · Partitioned kernel replays](SplitReceipts/README.md) | System 028 proves the unit ideal for nab00 in 141 parts and 12 kernel batches, reconstructed from 58 source modules. All five claims for system 177 pass on 84 parts reconstructed from 39 modules. System 238 proves the unit ideal for the eleven original equations of te0300w in characteristic 31. Its 37 source modules were verified in 84 parts and seven independent kernel batches. For system 252 the eleven original te0400w equations generate the unit ideal in characteristic 31. All 203 parts from 67 original modules passed in 17 kernel batches. The [index](SplitReceipts/Index.json) links each completed claim to its replay. |
| [3 · Quadratic displacement](Shift/README.md) | The two implications from the eleven normalized residue equations in Section 3.7 |
| [3 · Ordered samples](Chapter03/Lean/OrderedSample.lean) | Original remainders, signed errors and Jacobian residues, with the parity implication kept conditional |
| [3 · Constant chart 24](Chapter03/Lean/SecondFiniteConstantNeitherSplit.lean) | Two branches for the printed pair of residual equations in the second reflection |
| [3 · Sixth residual packet](Chapter03/Lean/SixthPacketExhaustion.lean) | Length at most four under the local hypotheses, lifting to a complete ring and exhaustion when four distinct branches have been supplied |
| [3 · Equal-order branches](Chapter03/Lean/FirstBalancedConic.lean) | The residual conic for two divergent branches of the same order has no solution in an odd-degree extension of the field generated by independent labels |
| [3 · First reflection](Chapter03/Lean/FirstRank/DVR.lean) | With sixteen algebraically independent fixed labels and the finite-center hypotheses, all odd coordinates admit division by the parameter over the discrete valuation ring. The [matrix certificate](Chapter03/Lean/FirstRank/Macaulay.lean) checks 619 multiples of three forms in 465 monomials. |
| [3 · Odd specialization](Chapter03/Lean/FirstSpecialize.lean) | Rational equations with finitely many nonvanishing conditions pass from independent labels and an odd extension to an odd number field. Above each prime one can choose a place of odd ramification and odd residue degree. Reduction of the equations and nonvanishing conditions at that place needs a separate proof. |
| [3 · System 019](Chapter03/Lean/FirstReduce019.lean) | Equivalence with three systems over extension fields and [elimination of the common zero case](Chapter03/Lean/FirstBoundary019.lean) using system 000. The other branches remain open |
| [3 · Eliminating the last parameter](Chapter03/Lean/FirstEliminant019.lean) | The nonzero quadratic and affine remainders reduce system 019 to a smaller solvability test, including the case of zero slopes. Excluding the remaining solutions is still required. |
| [3 · Open part of 019](Chapter03/Lean/FirstSliceGCD019.lean) | Over an algebraically closed field of characteristic 31, the eleven equations on $xD \ne 0$ reduce to a univariate gcd test with at most three parameters. The proof of equivalence still leaves the exclusion of common roots to be shown. |
| [3 · Matrix test for 019](Chapter03/Lean/FirstSliceMatrix019.lean) | The 15 polynomials in the reduced test have degree at most 58. Compare the rank of the 118 by 900 coefficient matrix before and after appending the coefficient column of $D^{59}$. The universal rank comparison remains open. |
| [3 · Two free parameters](Chapter03/Lean/FirstSliceUnit019.lean) | The ideal of system 019 contains 1 exactly when the three hyperplanes admit no solutions and the Smith form condition holds over $K[d]$ for every nonzero pair $(x,f)$ in an algebraically closed field of characteristic 31. All [three restrictions](Branches019Receipts/README.md) now have kernel checks. |
| [3 · Checking a fixed pair](Chapter03/Lean/FirstSliceVerify019.lean) | For nonzero $x,f$, a nonzero polynomial and two vectors over $K[d]$ can certify the test for all $d$, including every zero of the denominator. The existence of such certificates for every pair has yet to be proved. |
| [3 · Weights of the selected places](Chapter03/Lean/FirstPoleClosure.lean) | For a finite separable extension of the fraction field of a principal ideal domain, any selected places above one prime contribute their total weight in embeddings into a finite Galois overfield, at a fixed prime of that overfield. |
| [3 · Finite cover for system 019](Chapter03/Lean/FirstSliceJoint019.lean) | In the original ring the unit ideal is equivalent to the three augmented unit ideals and the existence of a covering tree. The tree still needs to be constructed. |
| [3 · Polynomial matrix for 019](Chapter03/Lean/FirstSliceSmall019.lean) | The unit ideal criterion reduces to two exceptional restrictions and membership in the column span of a four-by-twenty matrix over a localization. It includes the case $f=0$ without a reducedness assumption. The two exceptional restrictions have been verified. The column span test remains. |
| [3 · Conjugates at a place](Chapter03/Lean/FirstPoleRegular.lean) | The number of embeddings with at least one coordinate unbounded at a chosen place equals the sum of ramification indices times residue degrees at the corresponding primes. |
| [3 · Second pencil](Chapter03/Lean/SecondPoleLinkElimination.lean) | Elimination lemmas for the second pencil. Its parity calculation still requires the geometric cases. |
| [3 · Unbounded conjugates](Chapter03/Lean/FirstPoleNormal.lean) | The ramification and residue formula counts unbounded conjugates in any algebraically closed valued overfield with the specified center. The proof constructs its finite normal closure internally. |
| [3 · Two second-pencil tests](Chapter03/Lean/SecondPoleLinkPlaneRank.lean) | Rank restrictions on two open planes and [bounds on the slope](Chapter03/Lean/SecondPoleLinkSlope.lean) in the constant-pole calculation. |
| [3 · Seventeen scalar tests](Chapter03/Lean/FirstSliceSeventeen019.lean) | An equivalent criterion for system 019 uses 17 scalar generators in addition to the two exceptional loci. It still requires a certificate for the scalar ideal and the exceptional cases. |
| [3 · Parity of the pole sum](Chapter03/Lean/FirstPoleEscape.lean) | For coordinates fixed up to sign, the total number of escaping embeddings has the parity of the ramification and residue sum over primes fixed with trivial residue action. |
| [3 · Open planes](Chapter03/Lean/SecondPoleLinkOpenRows.lean) | The original mixed equations of the second pencil give both sets of elimination equations for the four columns. |
| [3 · First pencil](Chapter03/Lean/FirstPoleFiber.lean) | The embeddings of the original source field correspond bijectively to the points in the original affine fibre, including all 31 coordinates. [Parameter parity](Chapter03/Lean/FirstPoleParameter.lean) gives a valuation criterion for this argument. |
| [3 · Terminal chart of the second pencil](Chapter03/Lean/SecondOriginalTerminalValuation.lean) | The eight terminal equations and the stated chart and valuation hypotheses imply even local weight. The proof of those hypotheses at every required place remains separate. |
| [3 · Second pencil in the original coordinates](Chapter03/Lean/SecondPoleLinkCoordinates.lean) | The eleven equations and initial bounds give coefficient identities. In the [intermediate range](Chapter03/Lean/SecondPoleLinkMiddleRange.lean) the scale comparison and two-column elimination apply under explicit leading equations. Deriving all those equations at the physical places is still required. |
| [3 · Tenth coefficient, chart 0300b](Chapter03/Lean/FirstResidue235.lean) | The eleven equations of system 235 force the residue of d to vanish in characteristic 31. The extra inverse appears only in the contradiction argument. |
| [3 · Direct calculation for 019](Chapter03/Lean/FirstSliceDirect019.lean) | Checked recovery of the input coefficients and the ten variable permutations used for multiplication. The remaining combinations in the proof of the unit ideal still require verification. |
| [3 · A valuation for the actual series](Chapter03/Lean/FirstPoleGerm.lean) | The first pencil has a centred extension to a closed field containing the entire power series ring. The parameter has order 15 in the displayed base series, with an independent leading coefficient in slot 29. The [packet](Chapter03/Lean/FirstPoleUnit.lean) has exactly three normalized lifts per original point. |
| [3 · Specialization at 31](Chapter03/Lean/BReflection/OddAdicPlace31.lean) | An odd-degree number field admits a place above 31 with odd ramification and residue degrees. The [return to the original residue field](Chapter03/Lean/BReflection/WeightedOriginalResidue.lean) keeps track of changes introduced by weighted normalization. |
| [3 · Recovering the sixth chart](Chapter03/Lean/SixthBranchQuotients.lean) | With $Z$ and $e$ nonzero the original equations are equivalent to eleven normalized equations and the recovered value of $u$. The [deeper expansion](Chapter03/Lean/SixthPacketDeepShape.lean) includes 82 initial terms. |
| [3 · Ninth chart, system 103](Chapter03/Lean/FirstNinthPK103/Final.lean) | A direct unit ideal certificate for the eleven [dh00 equations](Chapter03/Lean/FirstNinthPK103/Original.lean) in eight variables over $\mathbb{F}_{31}$. This rechecks one of the six inputs to the ninth chart and leaves the finite system count unchanged. |
| [3 · Sixth branch coordinates](Chapter03/Lean/SixthBranchLabels.lean) | The six selected ratios of independent labels are algebraically independent. The [first and deeper scalings](Chapter03/Lean/SixthBranchFinal.lean) are evaluated on the specified representatives. |
| [3 · Enlarged monomial basis](Chapter03/Lean/FirstSliceEnlarge019.lean) | The calculation for 019 retains the first 33,157 slots and adds 10,601 for shifts of total degree at most eight. This lemma preserves previous rows. |
| [3 · Normalized sixth equations](Chapter03/Lean/SixthBranchNormalize.lean) | Under the chart conditions the normalized equations reduce to a polynomial system with a nonzero square root of $V$. The [bijection](Chapter03/Lean/SixthBranchLink.lean) uses the polynomial identities and the two limit tests. |
| [3 · Sign of the square root](Chapter03/Lean/SixthBranchParity.lean) | Changing the root from $o$ to $-o$ multiplies each of the eleven equations by its prescribed sign. Every odd row vanishes at $o=0$. This proves the sign rule used by the two coefficient tests. |
| [3 · Ninth chart, system 144](Chapter03/Lean/FirstNinthPK144/Final.lean) | The eleven original xh00 polynomials generate the unit ideal over the field of 31 elements. This is a second direct certificate for the six inputs to the ninth chart. |
| [3 · Tenth chart, system 151](Chapter03/Lean/FirstTenth151.lean) | The g000 case is impossible over any field of characteristic 31 under the stated table conditions. The proof uses the exact original equations and the checked ideal certificate. |
| [3 · Counting the sixth branch](Chapter03/Lean/SixthBranchResolved.lean) | Under the [seven coefficient conditions](Chapter03/Lean/SixthBranchCertificate.lean) and the stated assumptions on the series field and labels, there are 36 normalized points and 12 ordered centers. The [calculation on the original pencil](Chapter03/Lean/SixthBranchComplete.lean) proves these conditions. |
| [3 · The ordinary corner](Chapter03/Lean/FirstResidue0300.lean) | In odd degree over the field of 31 elements, the first eleven equations of system 235 with the two indicated zero coordinates force one of the two stated residue patterns. The [axis lemmas](Chapter03/Lean/FirstResidueAxes.lean) cover the stated projective tests. |
| [3 · Four combinations at once](Chapter03/Lean/FirstSliceQuartet019.lean) | The four extracted coordinates each certify a linear combination for system 019. The [index tables](Chapter03/Lean/FirstSliceJump019D.lean) cover all ten directions used to shift monomials. |
| [3 · Sixth branch, division checks](Chapter03/Lean/SixthBranchConvolution.lean) | High product coefficients certify the monic quotients in the truncated ring. The [first sample](Chapter03/Lean/SixthBranchFrontFactors.lean) passes all three quotient checks. |
| [3 · Original first pencil](Chapter03/Lean/SixthBranchSeriesContext.lean) | For the specified labels the [two initial jets](Chapter03/Lean/SixthBranchInitial.lean) yield exactly 36 normalized solutions for a valuation centered at zero. The [ordered count](Chapter03/Lean/SixthBranchComplete.lean) is 12. |
| [3 · System 019 through row 1627](Chapter03/Lean/FirstSliceBulk019M00102.lean) | The verified prefix from the eleven original inputs contains 1,617 row operations and 11,347 shifts. It reaches row 1627. The derivation of the constant 1 remains to be checked. |
| [3 · Sixth branch inputs](Chapter03/Lean/SixthBranchSpecialize.lean) | The proofs specialize the symbolic calculation to the required coefficients. The [specialized values](Chapter03/Lean/SixthBranchCandidates.lean) enter both jet checks. |
| [3 · Parity by residue degree](Chapter03/Lean/FirstPoleOdd.lean) | The ordered degree modulo two is the parity of the normalized packet count plus the numbers of retained places with odd residue degree for both pencils. The [comparison with the original fiber](Chapter03/Lean/FirstPoleBranchCount.lean) counts 36 normalized and 12 ordered solutions in the packet. For ordinary real targets the parity is the sum of the two remaining counts modulo two. Their values still need to be determined. |
| [3 · Ninth chart, system 128](Chapter03/Lean/FirstNinthPK128/Final.lean) | A third direct certificate for the six original inputs to the ninth chart. This contributes no additional case to the finite inventory. |
| [3 · System 019, four outputs](Chapter03/Lean/FirstSliceCacheJoin019.lean) | The initial 384-column calculation extends to [1,024 columns](Chapter03/Lean/FirstSliceWidth019D.lean). A [separate sum](Chapter03/Lean/FirstSliceLocalSum019.lean) checks the four entries at offsets 0, 16, 32 and 48 of tile 4201. These computations alone do not establish the unit ideal. |
| [3 · Four lifted branches](Chapter03/Lean/SixthBranchFibers.lean) | The original equations identify the four branches with the stated integral conditions, including the recovered scalar. |
| [3 · Low displacements](Chapter03/Lean/FirstPoleLowResult.lean) | On the first pencil, integrality in degrees four and above of the last degree-twelve factor implies integrality in all positive degrees. The constant coefficient may have a pole. |
| [3 · Direct verification of 019](Direct019/README.md) | [Candidate sources](Direct019/Plan.json) for the eleven original equations. The full run still requires all 1,159 modules and the stock checker at the endpoint. |
| [3 · Unbounded constant in the octic shift](Chapter03/Lean/FirstPoleLimit.lean) | With integral displacements in the last factor, a bounded upper shift and the stated bounds at the target odd scale, the vertical pole would express 31 independent labels using only 30 generators. |
| [3 · Equal-order pole](Chapter03/Lean/BReflection/BalancedConstantPole.lean) | The eight refined equations at the constant pole are inconsistent in characteristic zero when the leading coefficient $b$ is nonzero. |
| [3 · Ninth chart, system 134](Chapter03/Lean/FirstNinthPK134/Final.lean) | The eleven vh00 equations in eight variables generate the unit ideal in characteristic 31. This is the fourth of six direct certificates for the chart. |
| [3 · Compact verification of 019](Compact019/README.md) | A separate [candidate](Compact019/Plan.json) encodes intermediate vectors in five-bit slots. The 1,160 modules use the same eleven inputs. Both plans address a single finite system. |
| [3 · Fifth-order term](Chapter03/Lean/FirstPeakFifthIdeal.lean) | In the specified limiting system for the first pencil, the seven remainder rows force the fifth-order coefficient $G$ to vanish. The [integer identity](Chapter03/Lean/FirstPeakIdentity.lean) proves the obstruction without fixing $G$. |
| [3 · Five-bit arithmetic](Chapter03/Lean/FirstSliceTightSum019.lean) | A local calculation checks the compact representation of a second four-output sum for 019. It does not close the entire system. |
| [3 · Finite chart at the target scale](Chapter03/Lean/FirstPoleVisible.lean) | If the fourth and higher coefficients are integral, an escaping point forces a pole in the constant displacement or an odd scale strictly larger than that of the target. The [upper-shift pole](Chapter03/Lean/FirstPoleHighLabels.lean) and the bounded case both retain the two independent linear columns. |
| [3 · First odd variation](Chapter03/Lean/FirstPoleNullModes.lean) | In the integral chart, if the odd scale exceeds the target scale then the odd variation of the last factor has degree one through four in the squared variable. A constant variation contradicts independence of the [sixteen even labels](Chapter03/Lean/FirstPoleEvenLabels.lean). |
| [3 · Ninth chart, system 122](Chapter03/Lean/FirstNinthPK122/Final.lean) | The [eleven rh00 equations](Chapter03/Lean/FirstNinthPK122/Original.lean) generate the unit ideal over $\mathbb F_{31}$. This accounts for the fifth direct check used by the chart. |
| [3 · Ninth chart, corrected residues](Chapter03/Lean/FirstPeakNinthCorrection.lean) | The tenth row contains $+r^2$. Under the stated small-ratio limits, $z=-8/3$ gives $f=64/9$ and $p-j=512/27$. Neither $20$ nor $-40$ is possible. The proof checks the original row and the resulting scalar contradiction. Deriving all the limits at the place is a separate step. |
| [3 · Relative sizes of the two shifts](Chapter03/Lean/FirstPoleRatioUpper.lean) | At the target odd scale, a pole in the constant displacement forces the rescaled quartic coefficient to have a pole and dominate the rescaled constant. Both the [bounded pair](Chapter03/Lean/FirstPoleVisibleRank.lean) and the [three vanishing entries](Chapter03/Lean/FirstPoleSlopeRank.lean) would place all 31 labels in a field generated by 30 elements. |
| [3 · First pencil at the target scale](Chapter03/Lean/FirstPoleVisibleClosed.lean) | If the fourth and higher coefficients are integral and the odd scale is at most the target scale, every ordered coordinate is integral. In the [quartic calculation](Chapter03/Lean/FirstPoleMidBlocks.lean), the vanishing and nonvanishing alternatives for the fifth slot each leave at most 30 generators for 31 labels. |
| [3 · First pencil above the target scale](Chapter03/Lean/FirstPoleHiddenChart.lean) | In the same finite high chart, an escaping odd place must have a pole in the constant displacement and a strictly larger odd scale. For an integral constant, [seven inputs](Chapter03/Lean/FirstPoleSectorLabels.lean), four remainder entries and at most [four further coefficients](Chapter03/Lean/FirstPoleTangentBudget.lean) would give sixteen independent even labels from at most fifteen parameters. The [constant-pole argument](Chapter03/Lean/FirstPoleFiniteHighDone.lean) below excludes their simultaneous occurrence. |
| [3 · Ninth chart, system 111](Chapter03/Lean/FirstNinthPK111/Final.lean) | The [original h00 equations](Chapter03/Lean/FirstNinthPK111/Original.lean) in nine variables generate the unit ideal over $\mathbb F_{31}$. This supplies the sixth direct certificate used in the ninth chart. |
| [3 · Fifth chart, quartic pole](Chapter03/Lean/FirstPeakFifth.lean) | If the scaled tenth and ninth entries have zero residue and the scaled fifth remainder is a unit, then the scaled quartic entry has a pole. |
| [3 · Constant pole in the first pencil](Chapter03/Lean/FirstPoleAxisNormalize.lean) | In either normalized direction, the sixteen independent even labels would be generated by at most fifteen parameters under the [small correction](Chapter03/Lean/FirstPoleAxisElim.lean) or [dominant correction](Chapter03/Lean/FirstPoleAxisSlope.lean) equations. |
| [3 · Finite high coefficients of the first pencil](Chapter03/Lean/FirstPoleFiniteHighDone.lean) | At each retained odd pole of the first pencil, if the coefficients of degrees 5 through 10 of the degree-12 factor are integral, its coefficient of degree 4 has a pole. This includes the case of a pole in the constant displacement. |
| [3 · Two high axes](Chapter03/Lean/FirstPeakAxes.lean) | For integral displacements, either of the indicated nonzero minors forces both quotient parameters to be integral. The [discriminant check](Chapter03/Lean/FirstPeakDiscriminant.lean) descends the ratio of the eighth coefficient to the square of the tenth and excludes $30d^2-50d-3=0$ in odd residue degree. |
| [3 · Ninth chart, combined proof](Chapter03/Lean/FirstNinthFinal.lean) | The six certificates for systems 111, 103, 144, 134, 128 and 122 feed the specialization argument. For a field of characteristic zero and odd degree over the field generated by independent labels, the eleven original rows for $X^{32}$ have no solution with $a=0$ and $b\ne0$. |
| [3 · Tenth chart, nonzero fifth remainder](Chapter03/Lean/FirstTenthG.lean) | Under the same odd-degree and independence hypotheses, the original eleven equations for $X^{32}$ rule out $a\ne0$, $b=f=0$, $g\ne0$. Both the valuation specialization and the independent-label statement are checked. |
| [3 · Constant in a rescaled chart](Chapter03/Lean/FirstPeakRatios.lean) | Under the [three upper equations](Chapter03/Lean/FirstPeakHigh.lean) and the stated scale bounds, if either rescaled displacement is a unit, the rescaled constant is integral. Its reduced tenth equation retains the square of the linear displacement. |
| [3 · Sixth coefficient, two systems](Chapter03/Lean/FirstPeakSixPoleRows.lean) | The [finite chart](Chapter03/Lean/FirstPeakSixFiniteRows.lean) and the pole chart have separate starting systems. Each [elimination step](Chapter03/Lean/FirstPeakSteps.lean) must give an exact integer identity before the proof cancels a power of its nonzero pivot. |
| [3 · Sixth coefficient, pole calculation](Chapter03/Lean/FirstPeakSixPoleStep03.lean) | The three linked stages prove the six last consequences of the initial system in characteristic zero when the sixth pivot is nonzero. The conditions on the starting rows are explicit. |
| [3 · Comparable scales in the second odd direction](Chapter03/Lean/FirstPoleFreeBalance.lean) | The four limiting equations are incompatible over any field of characteristic zero. A [single integer identity](Chapter03/Lean/FirstPoleFreePolynomial.lean) combines the four cleared equations to give a nonzero constant. The derivation of these necessary equations from the place is a further step. |
| [3 · Limits in the two odd directions](Chapter03/Lean/FirstPoleFreeLinearLimit.lean) | A common normalization rules out the two balances in the direction with nonzero linear shift. In the [other direction](Chapter03/Lean/FirstPoleFreeOuter.lean) the three scalar equations imply a quartic and the last pair of homogeneous relations implies the ratios $136/45$ and $19/15$. Both results state the assumptions on their reduced equations. |
| [3 · Sixth coefficient, first finite steps](Chapter03/Lean/FirstPeakSixFiniteBlock3.lean) | The first eleven batches of exact row combinations preserve the equations in the bounded chart when the pivot is nonzero. |
| [3 · Sixth coefficient, finite elimination](Chapter03/Lean/FirstPeakSixFiniteBlock6.lean) | When the sixth pivot is nonzero, all nineteen groups of certified combinations take the original finite system to seven final equations, p307 through p313. The passage to the normalized system still needs to be checked. |
| [3 · Eighth coefficient, three limiting systems](Chapter03/Lean/FirstPeakOcticUnitEnd.lean) | The [small case](Chapter03/Lean/FirstPeakOcticSmallEnd.lean) and the unit case contradict the two active directions and the stated high equations. In the [large case](Chapter03/Lean/FirstPeakOcticDeepEnd.lean), both leading entries must be nonzero, both extra columns vanish and n = −120ab. These results assume the displayed systems. |
| [3 · Intermediate eighth-coefficient calculation](Chapter03/Lean/FirstPeakOcticMiddleLift.lean) | The Bézout identities give 1 for the [P column](Chapter03/Lean/FirstPeakOcticMiddleTraceP.lean) and p + 4/3 for the [Q column](Chapter03/Lean/FirstPeakOcticMiddleTraceQ.lean). At an active lift the system forces β = h² ≠ 0. The projection and lift equations are explicit hypotheses. |
| [3 · Real embedding of an odd residue field](Chapter03/Lean/FirstPoleFreeSigns.lean) | The residue field of the original place embeds in the reals when the residue degree is odd. For the normalized ratio $x=tr/(gc)$ this excludes both $3x^2+x+5=0$ and $9x^4-3x^3+22x^2-2x+10=0$ when $t$ is nonzero and the ratio is integral. The proof descends the ratio from the geometric residue field to the original place. |
| [3 · Three sixth-coefficient division tables](Chapter03/Lean/FirstPeakSixLeadTable.lean) | Lean checks the monic divisions for the leading, [polar](Chapter03/Lean/FirstPeakSixPolarTable.lean) and [regular](Chapter03/Lean/FirstPeakSixRegularTable.lean) tables over an algebra with a square-zero coordinate. The [triangular reduction](Chapter03/Lean/FirstPeakOcticMiddleLow.lean) at the intermediate eighth coefficient gives necessary conditions with both auxiliary columns retained. |
| [3 · Quartic pole, bounds for both displacements](Chapter03/Lean/FirstPoleWideEntry.lean) | On the actual first fiber with integral entries in degrees five to ten and a pole in degree four, the [quadratic and linear displacements](Chapter03/Lean/FirstPoleWideEnd.lean) grow at most as fast as the quartic parameter. The linear displacement admits the additional odd factor under the stated positive-order condition. |
| [3 · Local length](Chapter03/Lean/GenericLengthExact.lean) | The generic affine and eleven-row coordinate algebras both have length N over the target field. The [localized equivalence](Chapter03/Lean/OriginalLocalLength.lean) preserves local lengths at corresponding primes. |
| [3 · Second pencil at the exceptional scale](Chapter03/Lean/SecondActualShiftNormalized.lean) | At an actual height-one prime, the coefficient in slot 29 is a unit. Under the stated slope and remainder bounds, x and u are integral and the value of x·s is at most the value of f. The [physical shift estimate](Chapter03/Lean/SecondOriginalBounds.lean) keeps both original displacement variables. |
| [3 · Order-seven monic divisions](Chapter03/Lean/FirstPeakLayerTable.lean) | The five divisions keep the constant free. [Elimination of the eleven initial equations](Chapter03/Lean/FirstPeakLayerScalar.lean) over a characteristic-zero field uses a [homogeneous identity](Chapter03/Lean/FirstPeakLayerFour.lean) that forces the shift to vanish in the four-equation subsystem. |
| [3 · Intermediate octic center](Chapter03/Lean/FirstPeakOcticMiddleCenter.lean) | On the two normalized charts with active columns and nonzero determinant, the low and high systems force q = 1, p = −4/3, P = 0 and Q ≠ 0. [Exact rescaling](Chapter03/Lean/FirstPeakNormalized.lean) and [axis reductions](Chapter03/Lean/FirstPeakResidueAxes.lean) retain the displacements. Two separate certificates exclude the compensated tangent systems for the [P](Chapter03/Lean/FirstPeakOcticVerticalP.lean) and [Q](Chapter03/Lean/FirstPeakOcticVerticalQ.lean) columns under their displayed hypotheses. |
| [3 · Finite inputs on the ninth and tenth axes](Chapter03/Lean/FirstPeakFiniteExits.lean) | For an odd residue degree, the ninth axis excludes compact normalized inputs given the [six certificates](Chapter03/Lean/FirstNinthFinal.lean). On the tenth axis the finite exclusion uses a unit scaled G. With a pole of the constant and nonzero G, the [tenth-axis equations](Chapter03/Lean/FirstPeakPoleTen.lean) instead give 30d² − 50d − 3 = 0. |
| [3 · Ten ordered preimages](Chapter03/Lean/TenB/Published.lean) | The ordered degree N is at least ten. An even monic polynomial of degree 32 has a coefficient ball of radius 2⁻⁴⁸ throughout which every target of degree at most 32 has at least ten pairwise distinct ordered preimages. The minimum separation of the marker intervals is checked in the same file. |
| [3 · Matrix at the eighth coefficient](Chapter03/Lean/FirstPeakOcticMatrix.lean) | The matrix excludes an infinite direction when both displayed quadratic factors are nonzero and the columns are active. The [axis equations](Chapter03/Lean/FirstPeakOcticAxis.lean) retain projections through the ninth slot. The [two endpoint tests](Chapter03/Lean/FirstPeakThinTerminal.lean) treat the reciprocal quartic at a sixth unit. |
| [3 · Finite octic coordinates](Chapter03/Lean/FirstPeakOcticRankNull.lean) | The g = 0 chart has explicit coordinate identities. The [vertical center](Chapter03/Lean/FirstPeakOcticVerticalCenter.lean) records both displacement columns. Separate arguments read [eleven leading coefficients](Chapter03/Lean/FirstPeakLayerHeadRead.lean) and pass the tied system to a [place over 31](Chapter03/Lean/FirstPeakOddPlace31.lean) in an odd-degree number field. |
| [3 · Parity of the second reflection](Chapter03/Lean/SecondPoleLinkEscape.lean) | `I₂_mod_escape` expresses the parity of the second sum as the parity of a finite set of places. The [displacement equations](Chapter03/Lean/SecondPoleLinkShiftFinish.lean) exclude their remaining case under the stated first-coefficient identities. The count of places is still open. |
| [3 · The deep octic case](Chapter03/Lean/SecondPoleLinkPeakExtraDepthFast.lean) | The deep octic equations, bounds and gap are incompatible. The proof separates the [slow case](Chapter03/Lean/SecondPoleLinkPeakExtraDepthSlow.lean) from the fast case, whose parameter would have residue $-12/5$. |
| [3 · The eleven equations with both high coefficients nonzero](Chapter03/Lean/FirstPoleTiedBundle.lean) | `rows_integer` recovers 81 times each actual remainder coefficient from 1,341 integer terms. The [two scaling identities](Chapter03/Lean/FirstPoleTiedScaling.lean) and [pole clearing](Chapter03/Lean/FirstPoleTiedLayer.lean) preserve zeros before taking residues. |
| [3 · Four directions above 31](Chapter03/Lean/FirstPoleTiedRoot.lean) | `all_directions` sends each tied odd-place solution into one of the four normalized regions. The [residue obstruction](Chapter03/Lean/FirstPoleTiedNormalize.lean) for $f/(ax)$ descends to the original number field. The four cases still require separate exclusions. |
| [3 · Two coordinate tests in the finite octic case](Chapter03/Lean/FirstPeakOcticRankBP.lean) | With the stated matrix hypotheses and $g=0$, the free coordinate in each of the [two placements](Chapter03/Lean/FirstPeakOcticRankBQ.lean) must vanish. Both proofs use exact polynomial identities over a field of characteristic zero. |
| [3 · The remaining quartic directions](Chapter03/Lean/FirstPoleWideFinal.lean) | If the high coefficients stay bounded at a retained odd place, the odd scale lies strictly between the parameter scale and one. The [normalized directions](Chapter03/Lean/FirstPoleFreeEntry.lean) satisfy the leading equations, and the [linear comparison](Chapter03/Lean/FirstPoleFreeColumn.lean) rules out one branch. |
| [3 · One scale for each odd place](Chapter03/Lean/FirstPoleJointHigh.lean) | The [horizontal exclusion](Chapter03/Lean/FirstPoleHorizontalResultMap.lean) and the choice of an embedding give a single supported lift and a physical scale satisfying `Passage` at each retained odd place. This is a reduction of the first parity problem. |
| [3 · Restoring the octic system](Chapter03/Lean/FirstPeakOcticRankGerm.lean) | The normalized matrix equations imply the octic system after the indicated changes of coordinates. The [five variables](Chapter03/Lean/FirstPeakOcticRankFive.lean) occur in the packed order, and [three refined numerators](Chapter03/Lean/FirstPeakTieNumbers4.lean) vanish under the stated hypotheses. |
| [3 · Bounds for the second octic direction](Chapter03/Lean/SecondPoleLinkPeakExtraShiftMinor.lean) | The directional bounds give the minor estimate for the reduced expression. The [octic sum](Chapter03/Lean/SecondPoleLinkPeakExtraOcticSum.lean) and the [corrected last row](Chapter03/Lean/SecondPoleLinkPeakExtraFinalRow.lean) record the terms before cancellation. |
| [3 · Affine octic alternatives](Chapter03/Lean/FirstPeakOcticRankAffine.lean) | Under the stated axis, projection and nonvanishing hypotheses, the residual matrix forces v, b and g to be nonzero and at least one of P and Q to be nonzero. The [sampling lemma](Chapter03/Lean/FirstPeakOcticSampling.lean) transfers polynomial bounds to an integral argument. |
| [3 · Jets and shifts in the second pencil](Chapter03/Lean/SecondPoleLinkJetNeither.lean) | Under algebraic independence and the priority conditions, the chart with both flags false has neither the third nor the fourth jet. The [constant terms](Chapter03/Lean/SecondPoleLinkJetHeadPark.lean) and [shift estimate](Chapter03/Lean/SecondPoleLinkShiftLead.lean) use the unmodified row data. |
| [3 · Boundary inputs for the second pencil](Chapter03/Lean/SecondPoleLinkPeakDirectionRequirements.lean) | Each of the 29 input lists specifies a field exclusion. Membership of one in the corresponding ideal suffices. This interface does not establish the 29 exclusions. |
| [3 · Three hyperplanes](Branches019/README.md) | The [three receipts](Branches019Receipts/README.md) exclude common zeros on $x=0$, $D=0$ and $f=0$ in every field extension of $\mathbb F_{31}$. They cover 135, 306 and 203 modules respectively. The open set $xfD\ne 0$ remains. |
| [3 · Ordered pencils](Chapter03/README.md) | Three Jacobian residues, even geometric degree of the mixed map H, coordinate recovery and the second reflection, including the corrected sign in the row combination of Section 3.7 |
| [4 · Joint density](Chapter04/STATEMENTS.md) | Real chart closures and worst errors, quotient bases, B and C degeneracies, Euclidean bounds, Taylor limits, the projective double cover, all six levels of the Taylor flags and the generic parity criterion |
| [4 · The sphere of degree drop](Chapter04/Lean/Ch4/LiteralSphere.lean) | The unique nonzero class of the 24-sphere in degree 24 with mod-two coefficients, the two filling conditions and the nullhomotopy forced by an unframed disk extension |
| [4 · Both filling conditions](Chapter04/Lean/Ch4/FillingCoverage.lean) | The framed condition on the fundamental class, or the unframed disk extension, implies full coverage. The implication keeps its filling hypothesis. |
| [4 · Unframed disk](Chapter04/Lean/Prop47DiskCoverage.lean) | If the boundary admits the stated continuous unframed filling, the closure of the three actual wire families covers the whole target space. Existence of the filling is a separate question. |
| [5 · Intermediate estimates](Chapter05/Intermediate/README.md) | The first-edition audit covers 38 more named statements, including the adaptive lower bound of 1/2 in Section 5.4, the localization at two cuts and the directed witnesses. |
| [5 · Prescribed source counts](Chapter05/QuotaEvidence/README.md) | A single feasible example gives quotas for an adaptive preparation. The [construction](Chapter05/RollingQuota/QuotaRolling.lean) proves that all stage counts can be met while retaining the five original conclusions. |
| [5 · Theorem index](Chapter05/Published/README.md) | Links to 45 named statements in the first edition, with the corresponding historical audits |
| [5 · Joint rank](Chapter05/JointRank/README.md) | Transfer from the schedule certificate to the full derivative rank of the corresponding circuit |
| [5 · Unrestricted real boundary](Chapter05/Rolling/README.md) | The second term, its reciprocal remainder and sequential preparation, with the original verification records |
| [5 · Algebraic upper bounds](Chapter05/PrefixEight/README.md) | The unrestricted bounds D(8) ≤ 56 and D(9) ≤ 72 from actual prefix histories |
| [5 · Block evaluation and cuts](Chapter05/RawCut/README.md) | Integer rounding in §5.1 and the cut inequality for the original gate weights in §5.4 |
| [5 · Disjoint sources](Chapter05/SourceCapacity/README.md) | At each stage of Section 5.8, the requested disjoint sets exist exactly when the cumulative quota plus the cutoff rank fits the current pivot count. |
| [5 · Repeated differences at a cut](Chapter05/CutMultiplicity/README.md) | Under the stated pivot count and quotient bounds, the specified derivative trace admits disjoint pairs with a common nonzero difference. The argument allows unused multiplication gates. |
| [5 · Prefix dimensions](Chapter05/PrefixLower/README.md) | Eleven necessary dimensions for an open image, the fourth cut, and the upper bounds 44, 56, 72 and 88 at budgets 7 through 10 |
| [5 · Sharp fourth-cut dimensions](Chapter05/PrefixFull/README.md) | For budgets 6 through 11, the algebraic degrees are 32, 44, 56, 72, 88 and 108. At these degrees the minimum prefix dimensions are 9, 9, 5, 6, 6 and 6. |
| [5 · Printed source determinants](Chapter05/PrintedShort/README.md) | Eight exact residues for the seed 1234 recurrence in the first edition |
| [5 · Printed Jacobians](Chapter05/PrintedJ/README.md) | The seed-1234 Jacobians in rows 1 and 6 have determinants 659 and 390 modulo 1009. Both 119-module dependency closures passed kernel replay. They share 108 modules. |
| [5 · Complete printed table](Chapter05/PrintedTable/README.md) | The [verification record](Chapter05/RemoteEvidence/Index.json) covers all eight determinant pairs, the original layouts and the [surjectivity of the original variation maps](Chapter05/PrintedTable/src/PrintedDense/Table.lean). The 302-module closure has 163 fresh kernel replays and 139 checked dependencies. |
| [5 · Segmented construction](Chapter05/Transfer/README.md) | The [wiring replay](Chapter05/RemoteEvidence/README.md) verifies eight circuit templates, the 0.612 construction and analytic selection for sufficiently large budgets. |
| [5 · Lower limits](Chapter05/RemoteEvidence/Index.json) | For each of $d$, $d_{\mathrm{all}}$ and $d_{\mathrm{capped}}$, the normalized lower limit is at least $613/1000$. The [proof](Chapter05/Transfer/Endpoints/AllLimits.lean) applies the [comparison of the three models](Chapter05/Transfer/Endpoints/AnalyticWiring.lean) and the converse. |
| [5–6 · Prefix ranks and quartic geometry](Chapter05/PrefixBase/README.md) | Rank and reconstruction lemmas, horizontal cylinders, tilted closures and the projection test for a chamber |
| [6 · Eight-product histories](Chapter06/Eight/sources.json) | The actual finite sieve, generic flag finiteness, all 32 open images and 31 archived inverse checks |
| [6 · Contacts and radii](Chapter06/Quartic56/src/Ch6Upper/Plane56SectionBounds.lean) | When two intervals overlap, the projection width and chamber inradius control the inradius of the piece. The contact and connected-component statements are proved for the original chart. |
| [6 · Interval criterion](Chapter06/Quartic56/src/Ch6Upper/Plane56SectionOriginal.lean) | The open gap at degree 56 for eight products is nonempty exactly when the interval overlap occurs, equivalently when the graph test fails at some rational data and positive rational tolerance. The existence question remains open. |
| [6 · Euclidean error](Chapter06/Quartic56/src/Ch6Upper/Plane56JointEstimate.lean) | The joint error satisfies $c e_8^{53/2} \le J \le C e_8$ with positive constants. Positivity is equivalent to a gap at degree 56. The implication for degree 44 requires the dense-set control hypothesis. |
| [6 · Full-dimensional histories](Chapter06/History/src/Dominant32.lean) | Exactly 32 histories with at most eight products have images with nonempty interior in degree 56. Outside a polynomial zero set of measure zero, [the named charts](Chapter06/History/src/CanonicalBoundary.lean) give precisely the eight-product outputs. Density remains open. |
| [6 · Original charts](Chapter06/History/src/CanonicalLiteral32.lean) | For each named word the original register history and the guarded canonical chart have the same output set. |
| [6 · Canonical coordinates](Chapter06/History/manifest.json) | All 32 words, the split into nine deeper drops and 23 other words, and a lift with zero constant slots for every multiplication |
| [6 · Real open images](Chapter06/README.md) | All 21 horizontal and 11 tilted programs, with 57×57 derivatives and nine exact degrees per program |
| [6 · Typical costs](Lean/Ch6Upper/TypicalCostActual.lean) | Proposition 6.2 and the exact endpoints in Proposition 6.7 |
| [6 · Seven-product sieve](Lean/Ch6Upper/SevenFlagPublished.lean) | Rational exclusions at 43 and above 44, and one exceptional polynomial for all discarded paths at 44 |
| [6 · Row estimates and density](Lean/Ch6Upper/PublishedRowBounds.lean) | Strict matrix bounds on six closed boxes and the guarded chart criterion at degree 44 |
| [6 · Degree tables](Lean/Ch6Upper/PublishedSpectra.lean) | Exact constructions, open images and the density costs at degrees 29, 30 and 31 |
| [6 · Local convexity](Lean/Ch6Upper/LocalClassification.lean) | Reduction to one finite window and its [unconditional discharge](Lean/ActualClassification.lean) |
| [6 · Volume at degree 32](Lean/JetWords/SixCoverage.lean) | Six products suffice for more than 99.997403% of the 31-dimensional box at every positive weighted scale. The [probability bound](Lean/SixFreeProbability.lean) and the circuit inclusion are both verified. |
| [6 · Volume at degree 44](Lean/JetWords/SevenCoverage.lean) | Seven products suffice for more than 98.2722% of the 43-dimensional box at every positive weighted scale. The estimate combines the [loss grid](Lean/SevenVolumeTotalSplit.lean) with all eleven regional certificates. |
| [6 · Weighted boxes](Lean/WeightedBoxes.lean) | Exact invariance of the proportion of computable centered monic polynomials under positive weighted dilation |
| [6 · Simultaneous constraints](Lean/JointBoxResidual.lean) | Rectangular fixed points, a simultaneous residual equation and the normalized six-product consumer |
| [6 · Tilted history 56](Lean/Ch6Upper/Plane56History.lean) | The eight steps have pivots 2, 4, 5, 10, 14, 28, 24 and 56. The seventh pivot arises from cancellation. |
| [6 · Opposite signs](Lean/Ch6Upper/Plane56LiftAll.lean) | Regular realization at the three-coordinate bound and exact eight-product realization of every $X^{56}+q$ for $\deg(q)\le5$. |
| [6 · Boundary inverse](Lean/Ch6Upper/Plane56AxisInverse.lean) | A closed readout box of radius $2^{-92}$ around the translated reference point, with all coefficients restored on the eight-product circuit. |
| [6 · First degree-56 inverse](Lean/Ch6Upper/Plane56Positive.lean) | All 55 derivative columns and all rows of the positive chart certify a regular inverse on the closed box of radius $2^{-100}$. |
| [6 · Two planar tests](Lean/JetWords/Angles.lean) | Sharp angular radii and the [closed-component criterion](Lean/JetWords/Touch.lean) for a projected open interval |
| [7 · Presentations](EditionOne/Chapter07/sources.json) | Connected images, coverings, the cubic example and artificial components |
| [8 · Matrix strategies](EditionOne/Chapter08/sources.json) | The corrected entry point with all 293 source identities and 15 final audit reports |
| [9 · Binary forms, tensors and angular competition](EditionOne/Chapter09/sources.json) | All 566 source hashes, 15 binary probes and 16 reported endpoints including attainment for every nonempty menu |
| [10 · Sign approximation](Chapter10/README.md) | The component theorems for four products and arbitrary budgets, with separate source trees and original independent receipts |

The [archive guide](EditionOne/README.md) distinguishes original kernel receipts from new runs and lists the source graphs for Chapters 1, 2, 7, 8 and 9.

From the repository root, run `python -B MonographV2/check_all.py --test` to check the saved evidence and the rejection tests. Each chapter describes its separate clean-build command. Module and declaration counts measure the checked implementation. They do not measure the proportion of the book proved.

## Chapter 6 · Typical costs

The packet follows the target space in the book. A vector belongs to this space exactly when its leading coordinate is nonzero. The cost uses actual real programs, and a gap is the complement of the closure of the entire budget image in that space.

| Result | Lean declaration | Scope |
| --- | --- | --- |
| Proposition 6.2 | [published_typical_endpoints](Lean/Ch6Upper/TypicalCostActual.lean) | Finiteness and nonemptiness of typical costs, first open image, first gap-free budget, and the rational identity criterion |
| Proposition 6.2 | [published_degree_max](Lean/Ch6Upper/TypicalCostActual.lean) | Greatest degree at which the largest typical cost fits the budget |
| Proposition 6.7, general step | [extra_product_of_boundary](Lean/Ch6Upper/TypicalExtra.lean) | Assumes the preceding algebraic boundary lies below the degree, a nonempty open image at the given budget and universal coverage at the next budget |
| Proposition 6.7, stratum | [full_cost_stratum](Lean/Ch6Upper/TypicalExtra.lean) | Under next-budget coverage the open gap equals the interior of the next cost stratum |

The three applications at degrees 32, 44 and 56 require their own construction and boundary proofs. The indicator of an open gap stays symbolic. No exact value for the gap-free degree at budget 6, 7 or 8 follows from this checkpoint.

### Evidence for typical costs

The [manifest](Evidence/Typical/manifest.json) covers 113 project sources. The seven modules in this packet have strict elaboration and independent kernel evidence. Four archived replays match both the source and the locally rebuilt main object byte for byte. The other three have local replays. [Inspect.lean](Evidence/Typical/Inspect.lean) checks the axioms of all 199 declarations, including private ones. The 138 theorem constants include generated declarations. Six selected statements also have explicit axiom reports.

The recorded object hashes connect each historical replay to its source and build. Rebuilding does not require a matching binary hash across platforms. The two checks below verify the saved evidence and run negative tests from the repository root.

```sh
python -B MonographV2/replay.py
python -B MonographV2/test_replay.py
```

For a new build, use the toolchain and Lake lock in `StructureCompetition/Lean`. Once the dependencies and their Mathlib cache are available, run the following command. Use `--packages` to select another checkout of the same locked dependencies.

```sh
python -B MonographV2/replay.py --build
```

The build uses a temporary directory, the pinned sources, strict elaboration with trust level zero, a declaration audit, and `leanchecker -v` on each of the project namespaces. Generated objects are excluded from Git.

## Chapter 6 · Weighted boxes and fixed points

The proof of [coverageFraction_dilate](Lean/WeightedCoverage.lean) applies the transformation to the whole program image in both directions. The volume argument uses an injective measurable map with measurable inverse. It works for an arbitrary subset of the centered coefficient space. The identity [centeredRowsBox_fraction](Lean/WeightedBoxes.lean) specializes the comparison to the bounds `|x i| ≤ L^(r-i)` for every positive scale.

[BoxFixedPoint](Lean/BoxFixedPoint.lean) conjugates a continuous map of a rectangular box to the unit cube. [JointBoxResidual](Lean/JointBoxResidual.lean) combines a zero of the residual with an equality for the auxiliary coordinates. [SixNormalizedJoint](Lean/SixNormalizedJoint.lean) checks the normalized six-product interface. [SevenRectangles](Lean/SevenRectangles.lean) proves the covering of the ten central windows and the clipped scale identity. The [central cases](Lean/JetWords/Regions/Checked00.lean) and the measure argument below give the seven-product estimate on every positive scale.

The `Scales` packet covers three modules and the `Joint` packet covers four. Both have local strict elaboration, kernel replay and declaration audits. The three dependencies from [harfe's fixed-point project](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c) keep their [MIT license](Lean/FixedPointTheorems/LICENSE). The original sources of the two Sperner lemmas are unchanged. The application file uses the Lean 4.37.1 names `Finset.ne_empty_iff_nonempty.mp` and `continuous_subtypeVal`. The three source and main object digests agree with the original handoff. A fresh build also replays this dependency namespace.

```sh
python -B MonographV2/replay.py Scales --build
python -B MonographV2/replay.py Joint --build
```

## Chapter 6 · Seven-product sieve

[Proposition 6.5](Lean/Ch6Upper/SevenFlagPublished.lean) starts from the unnormalized program register. Each productive gate records its two input degrees in decreasing order and the new leading degree. Away from the zero locus of a single nonzero rational polynomial, every such history at degree 44 has the following triples.

```text
(1,1,2) (2,2,4) (4,4,8) (8,4,12) (12,12,24) (12,12,20) (24,20,44)
```

[Normalization](Lean/Ch6Upper/SevenFlagRawHistory.lean) preserves the recorded degrees. [Accounting](Lean/Ch6Upper/SevenFlagSamePath.lean) bounds the parameters of the given trajectory. The [enumeration](Lean/Ch6Upper/SevenFlagTraceFamily.lean) includes discarded branches, and [specialization](Lean/Ch6Upper/SevenFlagTraceSpecialize.lean) preserves a prescribed sequence. The [finite product](Lean/Ch6Upper/SevenFlagEveryPath.lean) combines the rational obstructions. The accompanying [45-coordinate map](Lean/Ch6Upper/SevenFlagOriginalGeneric.lean) has finite fibers and local uniform bounds on coordinates and reciprocal guards on a generic locus. The algebraic boundary is 44. The exact gap-free degree at seven products remains open.

The [manifest](Evidence/Sieve/manifest.json) pins 340 project sources. The declaration audit covers 1,444 declarations in 93 chapter modules, including generated and private constants. Three additional files only re-export existing library modules. Of the 96 records, 47 have local kernel replays and 31 have prior strict and replay logs with matching sources and objects. For the remaining 18, the archive supplies the four original SHA-256 digests. Both the source and main object have been matched, and the local strict log is included. Those 18 historical replay logs are available by digest only. The six new modules leading to `published_seven_sieve` have local kernel logs.

Run `python -B MonographV2/replay.py Sieve` to verify the archived evidence. Add `--build` to rebuild and replay the full dependency closure locally.

## Chapter 6 · Degree tables and local convexity

The [open image table](Lean/Ch6Upper/PublishedSpectra.lean) gives all degrees with nonempty interior. For six products these are the degrees through 28 together with 30 and 32. For seven products they are the degrees through 42 and degree 44. The least budgets for density at degrees 29, 30 and 31 are 7, 6 and 7.

The [monomial neighborhood](Lean/Ch6Upper/MonicNeighborhood.lean) and [fixed inverse](Lean/Ch6Upper/DifferentiableBox.lean) lemmas use arbitrary coefficient neighborhoods and differentiability on a closed box, respectively. The fixed inverse gives a unique preimage in the box and an invertible derivative there. The [typical cost result](Lean/Ch6Upper/TypicalCostSummary.lean) applies to the actual images at degrees 32, 44 and 56. It leaves the three indicators of a gap unevaluated.

The [first step](Lean/Ch6Upper/LocalClassification.lean) verifies four of the five inputs in the [first edition bridge](../Monograph/Legacy4371/Connections/LocalConvexityBridge.lean). The remaining condition is exactly the exclusion of degrees 57–61 at budget eight, equivalently d(8) ≤ 56. The [prefix obstruction](Chapter05/PrefixEight/src/PrefixEightBound.lean) proves D(8) ≤ 56 without a cap on intermediate degrees. The [completed classification](Lean/ActualClassification.lean) combines this with d(8) ≤ D(8) and the open-image witness in degree 56.

The larger algebraic degrees D(5), D(6), D(7), D(8) are 20, 32, 44, 56. The respective real density degrees d(6), d(7), d(8) remain in {30, 32}, {42, 44}, {55, 56}. Both convexity tests hold exactly when their triple is (32, 44, 56), (30, 42, 56) or (30, 42, 55). Neither test is assumed to hold. No triple is selected.

The [cross-chapter check](Evidence/Classification/manifest.json) covers 405 sources, matching all 222 common sources between the two packages. It includes the main object identities for the final module before and after kernel replay, 18 theorem declarations and 11 explicit reports. Run `python -B MonographV2/replay.py Classification --build` to rebuild all imports and the final theorem.

The [Upper manifest](Evidence/Upper/manifest.json) pins 411 sources, including the shared dependencies of the preceding packets. The audit covers 7,489 declarations in 130 chapter modules, including 5,312 theorem constants. There are three more import bridges. The 133 module records include 59 local replays and 56 prior pairs of logs matched by source and object. The same 18 historical entries as in the sieve retain the four digests and a local elaboration log. Counts include shared modules and should not be added across packets. Run `python -B MonographV2/replay.py Upper --build` for an independent build.

## Chapter 6 · The printed row bounds

The [uniform row criterion](Lean/Ch6Upper/PublishedRowBounds.lean) gives three constants strictly below the thresholds in the last three columns. They bound the inverse matrix in row norm, the preconditioned residual at the center and the derivative defect throughout the **closed** parameter box.

| Chart | Box radius | Inverse | Residual | Defect |
| --- | ---: | ---: | ---: | ---: |
| [Degree 42](Lean/Ch6Upper/OriginalBounds42.lean) | $2^{-60}$ | $277$ | $2^{-121}$ | $2^{-32}$ |
| [Degree 55](Lean/Ch6Upper/OriginalBounds55.lean) | $2^{-40}$ | $2^{18}$ | $2^{-160}$ | $1/4$ |
| [Alternative degree 55](Lean/Ch6Upper/OriginalBoundsH.lean) | $2^{-26}$ | $12500$ | $2^{-49}$ | $3/5$ |
| [Cubic line, six products](Lean/Ch6Upper/OriginalBoundsC6.lean) | $2^{-23}$ | $128$ | $2^{-150}$ | $1/4$ |
| [Cubic line, seven products](Lean/Ch6Upper/OriginalBoundsC7.lean) | $2^{-28}$ | $1024$ | $2^{-150}$ | $1/4$ |
| [Cubic line, eight products](Lean/Ch6Upper/OriginalBoundsC8.lean) | $2^{-32}$ | $512$ | $2^{-150}$ | $1/4$ |

The last two certificates use [43](Lean/Ch6Upper/ForwardC7.lean) and [55](Lean/Ch6Upper/ForwardC8.lean) individually checked forward columns. These bounds use the ordinary row norm. The [degree-44 reduction](Lean/Ch6Upper/ChartDensity44.lean) characterizes density on the locus of nonzero leading coefficient by the actual guarded chart. Outside an algebraic exception, one neighborhood and bound work for every preimage, the two reciprocal guards and a finite family of prescribed rational functions. The density question remains open.

Run `python -B MonographV2/replay.py RowBounds` to check the saved evidence. The [ten new modules](Evidence/RowBounds/manifest.json) reuse the exact sources from Upper and Sieve. Their 111 linked project objects must have identical digests. The independent checks run the official [replay function](Chapter03/Evidence/ExactReplay.lean) after comparing the resolved object path with the expected one. The [audit](Evidence/RowBounds/Inspect.log) lists 1,198 declarations, 1,068 theorem entries and 13 selected endpoints. Pass `--build` for a fresh replay.

## Chapter 6 · The six-product volume integral

[SixMomentAssembly](Lean/SixMomentAssembly.lean) integrates the distribution of the maximum over the 24 retained coordinates. It bounds the probability of the exceptional event by a number strictly below 25,961 / 1,000,000,000. [SixFreeProbability](Lean/SixFreeProbability.lean) accounts for the null hyperplane and restores the four free coefficients. The exact region `sixOriginalGood` occupies more than 99.997403% of the unit cube for coefficients of degrees 0 through 30. The conditional measure theorem `sixOriginalCovered_volume_of_chart` takes the inclusion of this good region in the set of outputs as a hypothesis.

The [evidence](Evidence/SixProbability/manifest.json) contains the strict elaboration and fresh kernel logs for all 16 modules, an audit of 263 declarations and 33 named reports. Run `python -B MonographV2/replay.py SixProbability --build` to rebuild the dependency closure.

## Chapter 6 · Exact coverage in degree 32

For every positive scale, six products suffice on more than **99.997403%** of the 31-dimensional box of centered monic degree-32 polynomials. [The final theorem](Lean/JetWords/SixCoverage.lean) uses the original coefficient coordinates. It gives a strict lower bound for the volume fraction. It leaves the density question open.

The [source choice](Lean/SixSourceVolumeFinalBridge.lean) splits the good region according to which entry realizes the maximum. All three implications to actual programs are proved. The [central case](Lean/JetWords/Gamma.lean) uses six charts, the [cone case](Lean/JetWords/Omega.lean) verifies its twelve rows, and the [outer case](Lean/JetWords/AllOuter.lean) uses ten more charts. The [dilation theorem](Lean/WeightedBoxes.lean) carries the unit-cube result to every positive scale.

Run `python -B MonographV2/replay.py Coverage32` to check the [saved records](Evidence/Coverage32/manifest.json). The [audit](Evidence/Coverage32/Inspect.log) covers 3,649 declarations in 197 modules, including 2,049 theorem entries and 303 named reports. Another 25 project modules share their source and object digests with earlier packets. [GraphReplay](Evidence/Coverage32/GraphReplay.lean) starts with the external imports and checks for any accidental import of a target. It submits each target in dependency order to Lean's kernel replay. The final module has a separate `leanchecker -v` record. Use `--build` for a fresh rebuild and replay.

## Chapter 6 · The seven-product integer checks

The checks for [case 04](Lean/JetWords/Slim/V04/CheckedResult.lean) and [case 05](Lean/JetWords/Slim/V05/CheckedResult.lean) use the same [2,107 instructions](Lean/JetWords/Slim/Graph.lean). Each case checks the signed quadratic calculation, all 36 rows and the extra positivity guard. The [integer evaluator](Lean/JetWords/Slim/Core.lean) proposes intermediate values at compilation time. Every block equality, including the validity bit, is proved in the kernel. A value that no later block reads is still the projection of the corresponding evaluated block.

The [manifest](Evidence/Central/manifest.json) covers 23 modules, including input data for cases 06 and 07. The two acceptance theorems concern cases 04 and 05 only. The [combined proof](Lean/JetWords/SevenCoverage.lean) uses these cases with the nine others.

Run `python -B MonographV2/replay.py Central` to check the archived records and `--build` for an independent rebuild. [GraphReplay](Evidence/Central/GraphReplay.lean) imports the external dependencies and rejects any target found among them. It sends the declarations of each target to the Lean kernel in dependency order. The [full inspection](Evidence/Central/Inspect.log) covers 1,360 declarations, 482 theorem entries and 15 named reports.

The [case 06 calculation](Lean/JetWords/Slim/V06/CheckedResult.lean) imports seven verified objects from Central. Its [five further modules](Evidence/Central06/manifest.json) close the same row and guard test for this case. The new declaration audit covers 196 entries, including 124 theorem entries. Run `python -B MonographV2/replay.py Central06` to verify the records.

### Checking another central case

[The input inventory](Evidence/RowInputs/sources.json) pins the source for each arithmetic job from case 02 through 10. It gives the source digests, the ordered stages needed for each case and the package revisions. The files for each job are independent once the graph and the integer lemmas are available. A listed input is not a successful replay record.

Use `python -B MonographV2/central_rows.py` to check the source digests and the partition of the 2,107 instructions. To build an individual case, give the path to the Lean 4.37.1 executables, the packages in the [Lake manifest](../StructureCompetition/Lean/lake-manifest.json) and a new output directory.

```sh
python -B MonographV2/central_rows.py --case 2 --bin /path/to/lean/bin \
  --packages StructureCompetition/Lean/.lake/packages --output /path/to/fresh-output
```

The build checks the declarations against the three permitted axioms, runs `leanchecker -v JetWords` on the isolated case, and compares the sources and objects before and after replay. It writes `verified.json` only after all checks succeed. The separate diagnostic `python -B MonographV2/integer_rows.py 2` needs NumPy. It computes each signed quadratic coordinate as an individual integer and reports the largest row ratio and the guard margin.

### Independent Linux replays

The [case records](Evidence/RowChecks) cover cases 02, 03, 07, 08, 09 and 10. Each isolated run compiled twelve modules on Lean 4.37.1, inspected 597 declarations including 214 theorem entries, and replayed every module with `leanchecker -v`. The six shared objects match the Windows build byte for byte. The [reader](row_receipts.py) checks each receipt, all fourteen logs, every source digest and the exact set of modules and endpoints.

Use `python -B MonographV2/row_receipts.py` to inspect these records offline. The six cases share dependencies. Their declaration counts overlap.

The [combined index](Evidence/RowChecks/manifest.json) has 42 distinct modules with 2,147 declarations including 834 theorem entries. The verifier derives the transitive import graph from all six roots and checks every duplicate against the other build. The six common modules and the data for case 07 agree with their Windows counterparts in [Central](Evidence/Central/manifest.json). The [regional proofs](Lean/JetWords/Regions) apply these calculations to the real coefficients.

## Chapter 6 · The seven-product loss grid

The [individual entries](Lean/VolumeGrid) evaluate the integer integration in Section 6.4 with 24 intervals in each of the first two coordinates, 288 in the third and denominator 2^36 for the rounded lower bounds. For each pair of indices the computation includes all 288 cells. The 24 slice totals give the [weighted loss](Lean/SevenVolumeTotalSplit.lean) of 3,946,762,319,226,112,845,519. After the prescribed normalization, the rational expression is strictly below 17,278 / 1,000,000. The measure argument uses this bound on the failure probability.

The [audit](Evidence/Grid/manifest.json) covers 1,312 declarations in 57 modules. Each pair of row and slice files has one independent kernel log naming both modules. Eight other modules have individual kernel logs. For `SevenVolumeWeightedAbstract`, the local source and main object match the archived four-digest receipt and the local elaboration log is included. The original kernel log is known by digest. Run `python -B MonographV2/replay.py Grid --build` for a fresh build.

## Chapter 6 · Seven products at degree 44

The [final theorem](Lean/JetWords/SevenCoverage.lean) bounds the volume fraction of centered monic polynomials of degree 44 computable with seven products. For every positive scale, the fraction is strictly greater than **98.2722%**. This lower bound leaves Euclidean density open.

In the original 43 coefficients, `original_cube_measurable` constructs a measurable subset on which every output has the required computation. Its measure exceeds 982,722 / 1,000,000. The proof uses the [rows for mode 0](Lean/JetWords/Regions/Checked00.lean) and the ten central cases. The theorem `seven_all_scales` then passes from the unit cube to every positive weighted scale.

Run `python -B MonographV2/replay.py Coverage44` to verify the [combined record](Evidence/Coverage44/manifest.json). The source graph has 421 modules, including two shared dependencies, `MatrixCertificates.MultiplicationDegree` and `MatrixCertificates.MultiplicationScaling`. Among the other 419 modules, 190 reuse identical parent objects, including all 42 from the independent Linux row checks. The [inspection](Evidence/Coverage44/Inspect.log) covers 13,337 declarations with 11,888 theorem entries and 728 named reports in the remaining 229 modules. Of these 229, 226 have fresh kernel logs and three use archived replay receipts with identical source and compiled object hashes. Adding `--build` checks the proofs again from source.

## Chapter 6 · Dilation of the three low coefficients

The [signed scalar theorem](Lean/JetWords/LowPlane.lean) finds a simple nonzero root for the two choices of dilation sign. Its coefficient functions may vary along each scaled path. The [high block](Lean/JetWords/HighBlock.lean) consists of 49 coordinates of weights 2 through 50. A derivative norm at most $2^{15}$ on the closed box of radius $2^{-100}$ bounds both logarithmic derivatives strictly by $2^{-79}$. [Restoring the original scale](Lean/JetWords/PhysicalRoot.lean) uses the maximum of the three weighted roots and the two specified slope intervals.

[The monomial program](Lean/JetWords/Monomial56.lean) realizes $X^{56}+aX^{24}+bX^2+cX+d$ for arbitrary real coefficients with eight products. Its second product at degree 28 yields the power of degree 24 after subtraction.

The [transfer to arbitrary targets](Lean/JetWords/ReadoutScale.lean) and [all low polynomials](Lean/JetWords/LowTargets.lean) use the explicit hypothesis `LocalPair`. It requires the two local readouts, their derivative bounds and their ranges. This packet proves the transfer and the uniform quartic exterior under those inputs. The separate construction of the two local inverse branches is outside this packet.

Check the [six modules and 17 reports](Evidence/LowPlane/manifest.json) with `python -B MonographV2/replay.py LowPlane`. Pass `--build` to compile and replay the full dependency closure.

The [55-parameter program](Lean/Ch6Upper/Plane56Chart.lean) realizes both active readout changes in eight products whenever the coefficient at index 31 is positive. Its [leading terms](Lean/Ch6Upper/Plane56Head.lean) are independent of the parameters. The [readout proof](Lean/Ch6Upper/Plane56Readout.lean) also adjusts the three free coefficients and constructs the two local readouts from solutions of the chart equations. The [analyticity proof](Lean/Ch6Upper/Plane56Analytic.lean) and [dyadic derivative evaluator](Lean/Ch6Upper/Plane56Dual.lean) use the same chart. The [formula check](Lean/Ch6Upper/Plane56Circuit.lean) identifies the finite expression with the real polynomial.

Run `python -B MonographV2/replay.py Plane56` for the [program and its 14 audit reports](Evidence/Plane56/manifest.json). The two inverse estimates below supply the local hypotheses used in [regular realization](Lean/Ch6Upper/Plane56LiftAll.lean).

## Chapter 6 · Inverse estimates and motion of a simple zero

The [weighted certificate theorem](Lean/Ch6Upper/Plane56Estimates.lean) keeps the bounds on the preconditioner, the center step and the defect. The [slope estimate](Lean/Ch6Upper/Plane56Slope.lean) transfers these bounds to the two low coefficients. The [implicit function argument](Lean/Ch6Upper/Plane56Implicit.lean) moves a simple zero in all 55 target coordinates with the reference size fixed.

The [positive](Lean/Ch6Upper/Plane56PosBase.lean) and [negative](Lean/Ch6Upper/Plane56NegBase.lean) base cases verify the center residuals and first derivative column for each sign. The [integer calculation](plane_witnesses.py) starts from the [original seed rows](../MultiplicationBudget/general-degree/low-plane-56-seeds.txt), rederives both dyadic centers and compares the stored integers with Lean. The complete positive calculation follows below.

Run `python -B MonographV2/replay.py Inverse56` to verify the [six modules and ten reports](Evidence/Inverse56/manifest.json). Run `python -B MonographV2/plane_witnesses.py` to reproduce the data.

## Chapter 6 · Positive inverse on the closed box

The [first branch](Lean/Ch6Upper/Plane56Positive.lean) has an analytic inverse on the entire closed target box of radius $2^{-100}$ in the maximum norm. Each chosen inverse point stays within $2^{-72}$ of the positive dyadic center. The derivative is invertible there, and the inverse obeys the bounds needed for perturbing the two low coefficients. The [general argument](Lean/Ch6Upper/Plane56Bridge.lean) applies the row estimates to the actual 55-variable map. The [certificate](Lean/Ch6Upper/Plane56PosCertificate.lean) checks all 55 rows with their interval derivatives.

Run `python -B MonographV2/replay.py Positive56` to check the [15 modules](Evidence/Positive56/manifest.json). Run `python -B MonographV2/plane_witnesses.py --columns Pos` to reconstruct all 55 positive derivative columns and the preconditioner from the seed. The declaration audit includes 320 entries, 247 theorem entries and 19 named reports. The [two-sign argument](Lean/Ch6Upper/Plane56Exact.lean) combines this branch and the opposite slope.

## Chapter 6 · Pivots of the degree-56 program

The [gate history](Lean/Ch6Upper/Plane56History.lean) verifies each input degree and the successive new pivots $2,4,5,10,14,28,24,56$ for the adjusted program under the sign condition $z_{31}>0$. In the seventh multiplication both inputs have degree 14. Subtracting a multiple of the earlier product exposes the [new degree-24 readout](Lean/Ch6Upper/Plane56Degrees.lean). The [trace](Lean/Ch6Upper/Plane56Trace.lean) proves that no earlier readout has that degree and transports the history through nonzero dilations.

The [reconstruction](Lean/Ch6Upper/Plane56HeadRows.lean) preserves the monic centered head and recovers the full vector from 55 coefficients. The [derivative theorem](Lean/Ch6Upper/Plane56Output.lean) gives surjectivity of the final coefficient derivative when a differentiable local right inverse is supplied.

Run `python -B MonographV2/replay.py Pivots56` for the [five modules](Evidence/Pivots56/manifest.json). Their declaration audit covers 98 entries including 75 theorem entries and 15 named reports.

## Chapter 6 · Two signs and exact low-degree perturbations

The [negative certificate](Lean/Ch6Upper/Plane56NegCertificate.lean) verifies all 55 derivative columns on the opposite branch. The [two slope ranges](Lean/Ch6Upper/Plane56Ranges.lean) ensure the sign choice works uniformly throughout the target box. The resulting [eight-product program](Lean/Ch6Upper/Plane56Exact.lean) computes every $X^{56}+q$ with $q$ of degree at most five. At a centered monic target whose coefficients of degrees 6 through 54 have absolute value at most $M$, it also suffices that the absolute value of the quartic coefficient exceed $(64(1+2^{100}M))^{52}$.

Run `python -B MonographV2/replay.py Box56` to check the [15 new modules](Evidence/Box56/manifest.json). Run `python -B MonographV2/plane_witnesses.py --all-columns` to recover both integer matrices, all derivative columns and both signed enclosures from the original seeds.

## Chapter 6 · A centered inverse at the degree-55 face

The [original axis point](Lean/Ch6Upper/Plane56AxisReference.lean) gives a centered target in degree 56 after translation. The [local inverse](Lean/Ch6Upper/Plane56AxisInverse.lean) realizes every perturbation of its 55 free coefficients in the closed box of radius $2^{-92}$ using eight products. The parameter box has radius $2^{-68}$ and the parameter at index 23 stays above $1/10$. The certificate subtracts $X^3$ on both sides of the auxiliary equation. The final polynomial has exactly the prescribed coefficients.

Run `python -B MonographV2/axis_witnesses.py` to reconstruct the reference data, 55 columns and 3,025 integer entries of the approximate inverse from the original seed. Run `python -B MonographV2/replay.py Axis56` to check the [eleven Lean modules](Evidence/Axis56/manifest.json) and their dependencies.

## Chapter 6 · Regular realization for the two sign ranges

For a centered polynomial satisfying the [low-coordinate bound](Lean/Ch6Upper/Plane56LiftAll.lean) with positive low size, the prescribed eight gates realize it and all sufficiently close targets. The local parameter selection is differentiable at the target. The derivative of the coefficient map there is surjective. The proof uses the two certified inverse branches and [continues the simple root](Lean/Ch6Upper/Plane56Motion.lean) as all coefficients move.

Run `python -B MonographV2/replay.py Regular56` to inspect the [five modules](Evidence/Regular56/manifest.json), including their links to the signed inverses, the implicit-function argument and the gate history.

## Chapter 6 · Two planar tests

[Angles](Lean/JetWords/Angles.lean) uses the real inner-product angle on the complex plane. It takes the infimum over unit directions of each cone, proves a bound at every unit vector and exhibits a vector attaining that bound. The cone of slopes between −1 and 1 has maximum angular distance π/4. Including the vertical line reduces it to π/8. These are the angular quantities in the example on page 141.

[Touch](Lean/JetWords/Touch.lean) proves the criterion on page 144 for any nonempty projected open interval. It is disjoint from every component of the complement of a closed set H exactly when one component of H contains the whole closed interval. The theorem also applies directly to a planar chamber with that projection. A two-point example verifies why testing endpoint membership separately can fail. No section of the inverse program map is assumed.

Run `python -B MonographV2/replay.py Planar` for the saved evidence, or add `--build` for a fresh elaboration and kernel replay.
