module

public import LogRank.RelayReadList
public import LogRank.SlotDualRobust

/-! A Walsh query at a common good position withstands arbitrary entrywise
perturbations of the response on the full word table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RelayRead

open Finset Matrix Real PairBlock
open scoped Classical

private theorem bases {D : Type} [Fintype D] [Nonempty D]
    {H : D → D → ℝ} (hw : SlotMove.Walsh H) :
    ∃ a b : Unit → D → D → ℝ, SlotMix.Family a ∧ SlotMix.Family b ∧
      ∀ i j, H i j = √(Fintype.card D : ℝ) * (a () i ⬝ᵥ b () j) := by
  let c := √(Fintype.card D : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c^2 = (Fintype.card D : ℝ) := Real.sq_sqrt (by positivity)
  let a : Unit → D → D → ℝ := fun _ i => c⁻¹ • H i
  let b : Unit → D → D → ℝ := fun _ i => Pi.single i 1
  refine ⟨a,b,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro _ i j
    simp only [a, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct, hw]
    split
    · rw [← hc']
      field_simp
    · simp
  · intro p q hpq
    exact False.elim (hpq (Subsingleton.elim p q))
  · intro _ i j
    simp [b, Pi.single_apply, eq_comm]
  · intro p q hpq
    exact False.elim (hpq (Subsingleton.elim p q))
  intro i j
  change H i j = c * ((c⁻¹ • H i) ⬝ᵥ Pi.single j 1)
  rw [dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc.ne']

variable {m d : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {P : Matrix (Fin m → Paths.Bits d) I ℝ} {Q : Matrix (Fin m → Paths.Bits d) J ℝ}
  {q : Fin m}

theorem robust (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ y, Q y ⬝ᵥ Q y = 1)
    (h₁ : Good P q) (h₂ : Good Q q)
    {F : (Fin m → Paths.Bits d) → (Fin m → Paths.Bits d) → ℝ} {t ε : ℝ}
    (ht : 0 ≤ t) (hl : PairBlock.Lift F P Q t) (he : 0 ≤ ε)
    (hd : ∀ u v, |Paths.signed (SlotTable.parity d) (u q) (v q) - F u v| ≤ ε) :
    √(Fintype.card (Paths.Bits d) : ℝ) * (3/4 - ε) ≤ t := by
  let G := Paths.signed (SlotTable.parity d)
  have hw : SlotMove.Walsh G := by
    intro i j
    unfold G
    rw [SlotTable.parity_orthogonal]
    by_cases h : i = j <;> simp [h]
  obtain ⟨a,b,ha,hb,hs⟩ := bases hw
  obtain ⟨e,he',hu⟩ := h₁
  obtain ⟨g,hg',hv⟩ := h₂
  let U := Fin m → Paths.Bits d
  let l := fun i : (Unit × Paths.Bits d) × U => e i.1.2 i.2
  let r := fun y : (Unit × Paths.Bits d) × U => g y.1.2 y.2
  let P' := SlotMix.samples P (fun z : Unit × Paths.Bits d => e z.2)
  let Q' := SlotMix.samples Q (fun z : Unit × Paths.Bits d => g z.2)
  have h : Lift (fun i y => F (l i) (r y)) P' Q' t := ProductRate.pull hl l r
  have hh (i y : (Unit × Paths.Bits d) × U) : |G i.1.2 y.1.2 - F (l i) (r y)| ≤ ε := by
    simpa only [G,l,r,he',hg'] using hd (l i) (r y)
  have h' := SlotDual.robust (ha.rows U) (hb.rows U) (P := P') (Q := Q')
    (fun i => hp (l i)) (fun y => hq (r y)) (Real.sqrt_nonneg (Fintype.card (Paths.Bits d):ℝ))
    (F := fun i y => G i.1.2 y.1.2) (fun i y => hs i.1.2 y.1.2) ht h he hh
  have h₀ : (3:ℝ)/4 ≤ 1 - (SlotMix.deviation (SlotMix.rowsAt a U) P' +
      SlotMix.deviation (SlotMix.rowsAt b U) Q')/2 := by
    unfold U P' Q'
    linarith only [hu a ha,hv b hb]
  have h₃ := (mul_le_mul_of_nonneg_left h₀
    (Real.sqrt_nonneg (Fintype.card (Paths.Bits d):ℝ))).trans h'
  linarith only [h₃]

end LogRank.RelayRead
