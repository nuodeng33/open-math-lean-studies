module

public import StructureCompetition.IsolatedGaps.DropTwentyFour

/-! The first and last operands are normalized before counting their actual free scalars. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def price (D : Finset ℕ) (a b : ℕ) :=
  (lowInputs D a).card+(lowInputs D b).card

def firstPrice (a b j : ℕ) :=
  if a=20 ∧ b=12 ∧ j=24 then 8 else price D₀ a b

variable {V : Reg} {e : ℕ → ℝ[X]} {s : Finset ℝ} {p q : ℝ[X]}
  {D : Finset ℕ} {j n : ℕ}

lemma drop_payment (he : GateRows V D₀ e) (hr : Recorded s D₀ e)
    (hp : GateInput V p) (hq : GateInput V q)
    (hd : p.natDegree = 20) (hf : q.natDegree = 12)
    (hz : (rowRemainder D₀ e (p*q)).natDegree = 24) :
    ∃ t : Finset ℝ, s ⊆ t ∧ Known t (p*q) ∧ t.card ≤ s.card+8 := by
  let u := recordRows s (lowInputs D₀ p.natDegree) p
  let t := recordRows u ((lowInputs D₀ 12).erase 8) q
  have hs : s ⊆ u := incl_record ..
  have ht : u ⊆ t := incl_record ..
  have hk := hr.mono (hs.trans ht)
  have ha : Known t p := (hr.operand he hp).mono ht
  have hq' := saved_eighth he hk hp hq hd hf hz ha
    (known_partial he hk hq hf (fun i hi => record_known u q hi))
  refine ⟨t,hs.trans ht,ha.mul hq',?_⟩
  have hu : u.card ≤ s.card+5 := by
    apply (record_size ..).trans
    rw [hd]
    exact Nat.add_le_add_left (by decide) _
  apply (record_size ..).trans
  rw [show ((lowInputs D₀ 12).erase 8).card = 3 by decide]
  omega

lemma first_payment (he : GateRows V D₀ e) (hr : Recorded s D₀ e)
    (hp : GateInput V p) (hq : GateInput V q)
    (hj : (rowRemainder D₀ e (p*q)).natDegree = j) :
    ∃ t : Finset ℝ, s ⊆ t ∧ Known t (p*q) ∧ t.card ≤ s.card+firstPrice p.natDegree q.natDegree j := by
  unfold firstPrice
  split
  next h => exact drop_payment he hr hp hq h.1 h.2.1 (hj.trans h.2.2)
  rw [price,← Nat.add_assoc]
  exact hr.product he hp hq

lemma record_new (he : GateRows V D e) (hr : Recorded s D e)
    (hp : p ∉ V) (hk : Known s p) (hj : (rowRemainder D e p).natDegree = j) :
    Tracked s (augment V p) (insert j D) := by
  subst j
  obtain ⟨_,_,_,_,h⟩ := he.new_column hp
  exact ⟨_,h,hr.with_column (hr.pay_product hk) _⟩

def Entrance (a b j : ℕ) :=
  a ∈ D₀ ∧ b ∈ D₀ ∧ 0 < b ∧ b ≤ a ∧ j ∉ D₀ ∧ j ≤ a+b ∧
    (j = a+b ∨ a+b ∈ D₀)

lemma enter_first (he : GateRows V D₀ e) (hp : GateInput V p) (hq : GateInput V q)
    (hl : q.natDegree ≤ p.natDegree) (hn : p*q ∉ V) :
    Entrance p.natDegree q.natDegree (rowRemainder D₀ e (p*q)).natDegree := by
  have hd := hp.monic.natDegree_mul hq.monic
  have hj := (he.rem_degree (p*q)).trans_eq hd
  refine ⟨he.shape _ hp.mem hp.monic.ne_zero,he.shape _ hq.mem hq.monic.ne_zero,
    hq.positive,hl,(he.enter hn).2,hj,?_⟩
  rcases hj.eq_or_lt with h|h
  · exact Or.inl h
  have hr := natDegree_add_eq_left_of_natDegree_lt (p := p*q)
    (q := -(rowRemainder D₀ e (p*q))) (by rw [natDegree_neg,hd];exact h)
  rw [rowRemainder,neg_sub,add_sub_cancel,hd] at hr
  have hu : rowProjection D₀ e (p*q) ≠ 0 := by
    intro hu
    rw [hu,natDegree_zero] at hr
    have := hq.positive
    omega
  exact Or.inr (hr ▸ he.shape _ (he.proj_mem _) hu)

end

end StructureCompetition.IsolatedGaps
