module

public import KhanBounds.Gap

@[expose] public section
namespace MultiplicationBudget.KhanBounds
open Polynomial BudgetAsymptotics.Circuit ReverseBounds
noncomputable section

/-- An unreduced product has degree a+b. Only an old row can cancel it. -/
structure Choice (D : Finset ℕ) (a b z : ℕ) : Prop where
  left : a ∈ D
  right : b ∈ D
  pos : 0 < b
  ord : b ≤ a
  fresh : z ∉ D
  le : z ≤ a+b
  matchTop : z = a+b ∨ a+b ∈ D

def fee (D : Finset ℕ) (n a b z : ℕ) :=
  max (rank D a + rank D b + max (forced D a b z).card (forced D b a z).card)
      (2*n - (gaps D a b z).card)

variable {K : Type} [Field K] [CharZero K] {V : Space K} {f g v u : K[X]}
  {D : Finset ℕ} {s : Finset K} {a b z n : ℕ}

lemma fee_lower (D : Finset ℕ) (n a b z : ℕ) :
    rank D a + rank D b ≤ fee D n a b z := by unfold fee; omega

omit [CharZero K] in
lemma Choice.of_pair (hf : Clean V f) (hg : Clean V g) (piv : Pivots V D)
    (ord : g.natDegree ≤ f.natDegree) (hv : v ∈ V)
    (fresh : (f*g-v).natDegree ∉ D) (le : (f*g-v).natDegree ≤ (f*g).natDegree) :
    Choice D f.natDegree g.natDegree (f*g-v).natDegree := by
  have deg := natDegree_mul hf.normal.ne_zero hg.normal.ne_zero
  refine ⟨piv.mem hf.mem hf.normal.ne_zero,piv.mem hg.mem hg.normal.ne_zero,hg.positive,
    ord,fresh,le.trans_eq deg,?_⟩
  rw [←deg]
  rcases le.eq_or_lt with he|lt
  · exact Or.inl he
  have hi : v.natDegree = (f*g).natDegree := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact lt.ne (natDegree_sub_eq_left_of_natDegree_lt h)
    rw [natDegree_sub_eq_right_of_natDegree_lt h] at lt
    omega
  have nz : v ≠ 0 := by
    rintro rfl
    simp at lt
  exact Or.inr (hi ▸ piv.mem hv nz)

lemma pay_both (hf : Clean V f) (hg : Clean V g) (piv : Pivots V D)
    (hv : v ∈ V) (h : Defined (generated s) V) (hd : D.card = n+2) (hz : 0 ∈ D)
    (cap : (f*g-v).natDegree ≤ z) :
    ∃ t : Finset K, t.card + (rank D f.natDegree + rank D g.natDegree +
      (forced D f.natDegree g.natDegree z).card) ≤ s.card + 2*n ∧
      Defined (generated t) (adjoin V (f*g)) := by
  obtain ⟨t,le,df⟩ := record_pair hf hg h piv hv cap
  have h₁ := lower_card hd hz (piv.mem hf.mem hf.normal.ne_zero) hf.positive
  have h₂ := lower_card hd hz (piv.mem hg.mem hg.normal.ne_zero) hg.positive
  have h₃ := free_card D f.natDegree g.natDegree z
  exact ⟨t,by omega,df⟩

theorem pay_fee (hf : Clean V f) (hg : Clean V g) (piv : Pivots V D)
    (hv : v ∈ V) (h : Defined (generated s) V) (hd : D.card = n+2) (hz : 0 ∈ D)
    (cap : (f*g-v).natDegree = z) (mon : u.Monic)
    (eu : u = (f*g-v).leadingCoeff⁻¹ • (f*g-v)) (ez : u.natDegree = z)
    (rows : ∀ j ∈ D, u.coeff j = 0) (adj : adjoin V (f*g) = adjoin V u) :
    ∃ t : Finset K, t.card + fee D n f.natDegree g.natDegree z ≤ s.card + 2*n ∧
      Defined (generated t) (adjoin V (f*g)) := by
  obtain ⟨t,ct,dt⟩ := pay_both hf hg piv hv h hd hz cap.le
  obtain ⟨w,cw,dw⟩ := pay_both hg hf piv hv h hd hz (z := z)
    (by rw [mul_comm];exact cap.le)
  obtain ⟨b,cb,db⟩ := gap_record hf hg h piv hv mon eu ez rows
  rw [mul_comm] at dw
  rw [←adj] at db
  unfold fee
  rcases le_total t.card w.card with le|le
  · rcases le_total t.card b.card with small|small
    · exact ⟨t,by omega,dt⟩
    exact ⟨b,by omega,db⟩
  rcases le_total w.card b.card with small|small
  · exact ⟨w,by omega,dw⟩
  exact ⟨b,by omega,db⟩

end
end MultiplicationBudget.KhanBounds
