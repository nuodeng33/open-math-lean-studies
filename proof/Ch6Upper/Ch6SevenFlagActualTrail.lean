module
public import Ch6Upper.Ch6SevenFlagTrailData
public import Ch6Upper.Ch6SevenFlagRepeat
public import Ch6Upper.Ch6SevenFlagExceptionalPayment

@[expose] public section

/-! Actual normalized flag history with all earlier paid products kept
in the growing genuine register space. The integer state is exactly the
printed recurrence state; no fabricated product or unrelated span. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section
variable {K : Type} [Field K]

theorem ActualTrail.pivots {V : Space K} {s : State} (h : ActualTrail V s) :
    Pivots V s.old := by
  cases h with
  | start => exact pivot_inputs K
  | step old data => exact data.pivots

theorem ActualTrail.fixed {V : Space K} {s : State} (h : ActualTrail V s) :
    0∈s.old ∧ 1∈s.old := by
  induction h with
  | start => decide
  | step old data ih =>
    exact ⟨Finset.mem_insert_of_mem ih.1,Finset.mem_insert_of_mem ih.2⟩

theorem ActualTrail.inputs_mem {V : Space K} {s : State} (h : ActualTrail V s) :
    (1:K[X])∈V ∧ (X:K[X])∈V := by
  induction h with
  | start =>
    exact ⟨Submodule.subset_span (by simp),Submodule.subset_span (by simp)⟩
  | step old data ih => exact ⟨old_mem ih.1,old_mem ih.2⟩

theorem ActualTrail.card {V : Space K} {s : State} (h : ActualTrail V s) :
    s.old.card=s.path.length+2 := by
  induction h with
  | start => decide
  | step old data ih =>
    simp only [addEdge,List.length_append,List.length_singleton,
      Finset.card_insert_of_notMem data.fresh]
    omega

/-- An earlier pair appearing with unreduced top degree in the history
is a genuinely paid product, with actual monic factors in the current
register space. -/
theorem ActualTrail.paid {V : Space K} {s : State} (h : ActualTrail V s)
    {a b : ℕ} (hpaid : (a,b,a+b)∈s.path) :
    ∃ F G : K[X], F∈V ∧ G∈V ∧ F.Monic ∧ G.Monic ∧
      F.natDegree=a ∧ G.natDegree=b ∧ F*G∈V := by
  induction h with
  | start =>
    change (a,b,a+b) ∈ ([] : List Edge) at hpaid
    simp at hpaid
  | @step V s f g v u old data ih =>
    change (a,b,a+b)∈s.path++[(f.natDegree,g.natDegree,(f*g-v).natDegree)] at hpaid
    rcases List.mem_append.mp hpaid with hit|hit
    · obtain ⟨F,G,hF,hG,mF,mG,dF,dG,hFG⟩ := ih hit
      exact ⟨F,G,old_mem hF,old_mem hG,mF,mG,dF,dG,old_mem hFG⟩
    · simp only [List.mem_singleton,Prod.mk.injEq] at hit
      exact ⟨f,g,old_mem data.left.mem,old_mem data.right.mem,data.left.normal,data.right.normal,
        hit.1.symm,hit.2.1.symm,new_mem _ _⟩

theorem ActualTrail.repeatOK {V : Space K} {s : State} (h : ActualTrail V s)
    {f g v u : K[X]} (data : NormalizedStep V s.old f g v u) :
    repeatOK s f.natDegree g.natDegree (f*g-v).natDegree := by
  unfold MF25.SevenFlag.repeatOK
  by_cases hpaid : (f.natDegree,g.natDegree,f.natDegree+g.natDegree)∈s.path
  · right
    obtain ⟨F,G,hF,hG,mF,mG,dF,dG,hFG⟩ := h.paid hpaid
    refine ⟨paid_pair_bound h.pivots data.left data.right hF hG mF mG dF dG hFG
      data.outside data.correction data.fresh,?_⟩
    rintro ⟨he,hsec,hbig⟩
    have htop : 2*f.natDegree∈s.old := by
      have hm := h.pivots.mem hFG (mul_ne_zero mF.ne_zero mG.ne_zero)
      rw [natDegree_mul mF.ne_zero mG.ne_zero,dF,dG,←he] at hm
      simpa only [two_mul] using hm
    exact paid_equal_second_pivot h.pivots data.left data.right hF hG mF mG
      rfl he.symm dF (dG.trans he.symm) hFG data.outside data.correction data.fresh htop hsec hbig
  · exact Or.inl hpaid

theorem ActualTrail.next_choice {V : Space K} {s : State} (h : ActualTrail V s)
    {f g v u : K[X]} (data : NormalizedStep V s.old f g v u) :
    (f*g-v).natDegree∈choices s.old f.natDegree g.natDegree := by
  have deg := natDegree_mul data.left.normal.ne_zero data.right.normal.ne_zero
  have hle : (f*g-v).natDegree ≤ f.natDegree+g.natDegree := data.le.trans_eq deg
  apply choice_mem
  by_cases ht : f.natDegree+g.natDegree∈s.old
  · right
    refine ⟨ht,?_,lt_of_le_of_ne hle (fun e=>data.fresh (e.symm ▸ ht)),data.fresh⟩
    by_contra! hz
    exact data.fresh (Nat.eq_zero_of_le_zero hz ▸ h.fixed.1)
  · left
    refine ⟨ht,?_⟩
    rcases data.le.eq_or_lt with hEq|hlt
    · exact hEq.trans deg
    have hi : v.natDegree = (f*g).natDegree := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with hv|hv
      · exact hlt.ne (natDegree_sub_eq_left_of_natDegree_lt hv)
      rw [natDegree_sub_eq_right_of_natDegree_lt hv] at hlt
      omega
    have hnz : v≠0 := by
      rintro rfl
      simp at hlt
    exact False.elim (ht (deg ▸ (hi ▸ h.pivots.mem data.correction hnz)))


/-- A normalized actual step enters the literal state sieve whenever
its accumulated geometric loss is at most seven. -/
theorem ActualTrail.next_in_states {V : Space K} {s : State} (h : ActualTrail V s)
    {n : ℕ} (hs : s∈states n) {f g v u : K[X]}
    (data : NormalizedStep V s.old f g v u)
    (hbudget : s.loss+gateLoss s.old f.natDegree g.natDegree (f*g-v).natDegree≤7) :
    addEdge s f.natDegree g.natDegree (f*g-v).natDegree∈states (n+1) := by
  apply state_push hs (h.pivots.mem data.left.mem data.left.normal.ne_zero)
    (h.pivots.mem data.right.mem data.right.normal.ne_zero) (h.next_choice data)
  exact ⟨data.left.positive,data.right.positive,data.ord,h.repeatOK data,hbudget⟩

#print axioms ActualTrail.paid
#print axioms ActualTrail.repeatOK
#print axioms ActualTrail.next_in_states
end
end MF25.SevenFlag
