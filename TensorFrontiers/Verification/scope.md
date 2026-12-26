# TR-10 statement review

An independent OpenAI Codex agent reviewed revision `7e945ff1b9c9e026ce55971f58606236fc601bec` on 26 December 2026. The reviewer had no implementation role. The TR10 source tree identifier is `442bc487e8d0cbfb0129e014c9be56a51cb00f32`. The upstream TR-10 README blob identifier is `d5dc34799f571be32180590c3a9382aedd211f9d`. This record summarizes the agent's findings.

**Verdict.** The reviewer found no material mismatch with the original target.

In `Entrywise.lean`, lines 60–73, `answer` negates universal equality for order at least three and dimension at least two. Invariance covers all slot permutations. Each complex approximating sequence is chosen before quantifying over entries. Ordinary factors vary independently by slot. Power summands have unrestricted complex coefficients. Natural budgets include zero and allow zero padding. `Model.lean`, lines 18–57, and `Entrywise.lean`, lines 17–39, identify the closures with the required entrywise limits.

The witness in `Cubic/Counterexample.lean` uses 1428 vertices and 9215 labels. `Cubic/Verify/Obstruction.lean` combines `Upper.Data.upper` with the symmetric obstruction. In `Cubic/Upper/Frame.lean`, local comparisons certify a single approximation sequence across all coordinates. `Cubic/Normalize.lean` starts with arbitrary symmetric approximations and imposes no convergence rate.

In `Cubic/Compress.lean`, the flattening minor and simultaneous restriction and reconstruction preserve both rank predicates at every budget. `Negative.lean` supplies `exact_separation`. `Entrywise.lean` proves that both minima exist for the same concise cubic. Its ordinary border rank is 9215. Polarization and the obstruction put its symmetric border rank between 9216 and 36860. `Concrete.lean` supplies a fixed rational witness. Padding gives a failure in each cubic dimension at least 9215. The argument leaves the exact symmetric border rank and other orders open.

This was a source review only. The reviewer did not compute table entries, run Lean or inspect build, replay, axiom or Comparator logs. This is an AI review and carries no claim of human peer review.
