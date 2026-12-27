module
public import HundredAdaptiveEnd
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

/-- Exact source availability at a single genuinely reached preparation
start, with the already fixed earlier source sets. Nothing about other
Reach states or other earlier source choices is quantified here. -/
def SourceAt (p:ℕ) (before:Finset ℕ) (M:ℕ) (G:ℕ→Finset ℕ) : Prop :=
    ∃ A:Finset ℕ,0<A.card ∧ SourceSizeOK sched p A ∧ SourceBeforeOK before A M ∧
      (∀ i∈Icc 1 (p-1),Disjoint (G i) A) ∧
      (p=sched.g→(n:ℝ)/2≤((sourceUnionOne (p-1) G∪A).card:ℝ))

/-- The actual next preparation state, from the chosen previous real
execution followed by precisely the ordinary replay of the intervening
gap. It is not universally quantified over arbitrary Reach states. -/
def nextBefore {k:ℕ} (hk':k<sched.g)
    (pref:AdaptivePrefix valid hp_cut sched chron first k) : Reach P (sched.b_start (k+1+1)) :=
  let hkk:k∈Icc 1 k:=mem_Icc.2 ⟨pref.hk,le_rfl⟩
  let hbk:=sched.hb_range (k+2) (mem_Icc.2 ⟨by omega,by omega⟩)
  let hchron:=chron k pref.hk hk'
  let prev:=(pref.tbl k hkk).after valid hp_cut sched
  let gap:=sched.b_start (k+2)-sched.b_end (k+1)
  let s_gap:=replayOrd valid prev gap (by omega)
  ⟨s_gap.val,by
    have hGap : sched.b_end (k+1)+gap=sched.b_start (k+2):=by omega
    simpa only [hGap,show k+1+1=k+2 by omega] using s_gap.property⟩

theorem nextBefore_contains {k:ℕ} (hk':k<sched.g)
    (pref:AdaptivePrefix valid hp_cut sched chron first k) :
    ((pref.tbl k (mem_Icc.2 ⟨pref.hk,le_rfl⟩)).after valid hp_cut sched).val⊆
      (nextBefore valid hp_cut sched chron first hk' pref).val := by
  unfold nextBefore
  have hbk:=sched.hb_range (k+2) (mem_Icc.2 ⟨by omega,by omega⟩)
  have hchron:=chron k pref.hk hk'
  exact replayOrd_mono valid _ _ (by omega)

theorem next_actual_dth {k:ℕ} (hk':k<sched.g)
    (pref:AdaptivePrefix valid hp_cut sched chron first k) :
    ∃ M,ActualDth sched (nextBefore valid hp_cut sched chron first hk' pref).val M := by
  have hDpos : 0<sched.D:=by rw [sched.hD_eq]; omega
  have hsub:=nextBefore_contains valid hp_cut sched chron first hk' pref
  have hDcount : sched.D≤((nextBefore valid hp_cut sched chron first hk' pref).val.filter (fun a=>0<a)).card:=by
    refine pref.hM.trans (card_le_card ?_)
    intro x hx
    obtain ⟨hmem,hx⟩:=mem_filter.1 hx
    exact mem_filter.2 ⟨hsub hmem,lt_of_lt_of_le pref.Mpos hx⟩
  exact exists_dth_largest_pos _ _ hDpos hDcount

def FirstSourceAvailable : Prop :=
   ∃ M,ActualDth sched first.val M ∧ SourceAt sched 1 first.val M (fun _=>∅)

def NextSourceAvailable {k:ℕ} (hk':k<sched.g)
    (pref:AdaptivePrefix valid hp_cut sched chron first k) : Prop :=
  ∃ M,ActualDth sched (nextBefore valid hp_cut sched chron first hk' pref).val M ∧
     SourceAt sched (k+1) (nextBefore valid hp_cut sched chron first hk' pref).val M pref.G

/-- No arbitrary histories: only the formed actual AdaptivePrefix object
from the original starting state, coherent previous replays, current
retained law and actual tagged rows. -/
def ActualPrefixSourcePolicy : Prop :=
  FirstSourceAvailable sched first ∧
  ∀ (k:ℕ) (hk':k<sched.g) (pref:AdaptivePrefix valid hp_cut sched chron first k),
    NextSourceAvailable valid hp_cut sched chron first hk' pref

#print axioms next_actual_dth
end
end MultiplicationBudget.RollingFourier.Printed100
