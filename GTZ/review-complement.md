# RA-18 weighted complements | Independent AI source review

I compared the six modules below with the real statement in the [RA-18 entry](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/8fe53be9731b46f63a1484d7f9d60aeb95dd962a/randomized-and-low-rank-approximation/RA-18/README.md), RA18.Model and the imported definitions of Wins, Obstructed and Extremal. I found no mathematical or quantifier discrepancy in the reviewed implications. This was a read-only source review, without compiling or replaying Lean.

**Original cases proved here.** For every $1\le r<n$ with $\min(r,n-r)\le2$, rank_or_corank_two proves the original Claim, including a nonsingular block and Euclidean operator norm at most $\sqrt n$. The choice precedes the universal input vector. Uniform weights are exactly $1/n$ on the original labels. The two weighted base ranks follow from the empty size windows.

**Conditional steps.** For $0<w_i<1$ the complement uses $\operatorname{diag}(\sqrt{w_i(1-w_i)})A$. The paired columns have complementary dimensions and full rank. Winning on a square restriction implies interpolation there. The slack identity then leaves a nonnegative sum of squares and transfers Wins to the complementary indices. A zero slack at a winning set transfers to a nonzero null direction with identical vanishing labels. This also transfers Obstructed, which permits zero slack and therefore differs from failure of Wins at the same weights.

At the least failing rank, the strict budget and lower-rank hypotheses force at least $2r$ labels. The independent support bound gives at most $r(r+1)/2$ after compression. At exactly $2r$, both weighted partners have independent outer products and the complementary winning sets agree. The size window refers to weighted labels.

**Remaining scope.** At rank three the window leaves exactly six labels. The hypothesis of rank_or_corank_three still requires exclusion of every strict-budget weighted obstruction on such a full-rank system with independent outer products. The known unweighted six-row theorem alone does not supply that hypothesis. No unrestricted proof of rank three, corank three or general real RA-18 follows from these modules alone.

Reviewed modules and SHA-256 prefixes were ComplementSpace CA5897CD55DF, ComplementIdentity FD0D63B138B2, ComplementContact 4E95F8074F77, ComplementRank F17BC96E4455, ComplementBalance 95E568FBD44D and ComplementEnds C3623E0E755E.
