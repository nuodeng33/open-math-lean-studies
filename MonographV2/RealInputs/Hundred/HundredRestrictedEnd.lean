module
public import HundredRestrictedFirstNext
@[expose] public section
namespace MultiplicationBudget.RollingFourier.Printed100
open Finset Real OriginalOuter OriginalIndex ActivationBudget CutRanks Variations Specialization LocalFlags
noncomputable section
variable {K:Type} [Field K] [CharZero K]
variable {P:Route K} {n bound p_cut:ℕ} {s_real:ℝ}
variable (valid:P.Valid bound n) (hp_cut:p_cut≤n)
variable (sched:OriginalPrepSchedule P n p_cut s_real)
variable (chron:∀ p,1≤p→p<sched.g→sched.b_end (p+1)≤sched.b_start (p+2))
variable (first:Reach P (sched.b_start 2))

def OriginalSuccess : Prop :=
  ∃ pref:AdaptivePrefix valid hp_cut sched chron first sched.g,
    OriginalOneConclusions valid hp_cut sched chron first pref

/-- A concrete actually constructed prefix at which the original input
cannot supply a next source (with its prescribed size, actual threshold,
previous-set disjointness, and final union ≥ n/2). No mathematical or
sampling failure is disguised as a missing input: the true Dth exists. -/
def MissingNextOriginalSource : Prop :=
  ∃ (k:ℕ) (hk':k<sched.g) (pref:AdaptivePrefix valid hp_cut sched chron first k),
    (∃ M,ActualDth sched (nextBefore valid hp_cut sched chron first hk' pref).val M) ∧
    ¬NextSourceAvailable valid hp_cut sched chron first hk' pref

/-- Advance a selected actual prefix, trying only its actual next source.
The only possible stop is failure of that precise original source input;
otherwise the same true law and all five original estimates are obtained. -/
theorem original_success_or_missing_source (hn:N₀_sched≤(n:ℝ)) (hs:0<s_real)
    (hfirst:FirstSourceAvailable sched first) :
    OriginalSuccess valid hp_cut sched chron first ∨
      MissingNextOriginalSource valid hp_cut sched chron first := by
  classical
  have hgen : ∀ rem k, k+rem=sched.g →
      (pref:AdaptivePrefix valid hp_cut sched chron first k) →
      OriginalSuccess valid hp_cut sched chron first ∨
      MissingNextOriginalSource valid hp_cut sched chron first := by
    intro rem
    induction rem with
    | zero =>
      intro k hk pref
      have he:k=sched.g:=by omega
      subst k
      exact Or.inl ⟨pref,adaptive_end valid hp_cut sched chron first hn hs pref⟩
    | succ rem ih =>
      intro k he pref
      have hk':k<sched.g:=by omega
      by_cases hnext:NextSourceAvailable valid hp_cut sched chron first hk' pref
      · obtain ⟨pref'⟩:=restricted_next valid hp_cut sched hn hs chron first hk' pref hnext
        exact ih (k+1) (by omega) pref'
      · exact Or.inr ⟨k,hk',pref,next_actual_dth valid hp_cut sched chron first hk' pref,hnext⟩
  obtain ⟨pref⟩:=restricted_first valid hp_cut sched hn hs chron first hfirst
  exact hgen (sched.g-1) 1 (by have:=sched.hg_ge; omega) pref

/-- Original continuation assumption only on actual prefixes: every
actual chosen-and-executed preparation prefix permits selection of the
next original source. No universal requirement on arbitrary Reach or
arbitrary earlier legal source tuples. -/
theorem original_rolling_restricted_one (hn:N₀_sched≤(n:ℝ)) (hs:0<s_real)
    (policy:ActualPrefixSourcePolicy valid hp_cut sched chron first) :
    OriginalSuccess valid hp_cut sched chron first := by
  rcases original_success_or_missing_source valid hp_cut sched chron first hn hs policy.1 with h|h
  · exact h
  · obtain ⟨k,hk',pref,_,hmissing⟩:=h
    exact (hmissing (policy.2 k hk' pref)).elim

#print axioms original_success_or_missing_source
#print axioms original_rolling_restricted_one
end
end MultiplicationBudget.RollingFourier.Printed100
