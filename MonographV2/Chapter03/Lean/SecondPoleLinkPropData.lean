import SecondPoleLinkAxes

/-! The proportional system is read off the two actual columns and the
mixed row of the four-color map. The independent case is kept separate. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

open MultiplicationBudget.BReflection.QuarterRank
open Set
set_option maxHeartbeats 3200000
set_option maxRecDepth 25000

variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

omit [CharZero E] in
theorem eight_required (z : QuarterRank.Source E) (hy : AlgebraicIndependent ℚ (baseOut z))
    (p : Fin 8 → E) (hk : ∀ i : Fin 31, i.val < 13 → z i ∈ IntermediateField.adjoin ℚ (range p)) :
    AlgebraicIndependent ℚ p := by
  let K := IntermediateField.adjoin ℚ (range p)
  have ho (j : Fin 8) : baseOut z j ∈ K := even_column_mem K z hk j
  by_contra h
  exact (rank_range_dep p h).not_ge (readout_rank hy ho)

omit [Algebra ℚ E] in
theorem pair_columns (z : QuarterRank.Source E) (hx : ZeroRows (exchange z))
    (hm : z 23 ≠ 0) (hi : z 15 ≠ 0)
    (hn : z 16*z 23=z 15*z 24) (hf : z 17*z 23=z 15*z 25) :
    let w := oddScale (z 23)⁻¹ z
    w 13=w 15*head21 w ∧ w 14=w 15*head22 w ∧
    w 16=w 15*w 24 ∧ w 17=w 15*w 25 ∧
    w 18=w 15*head26 w ∧ w 19=w 15*head27 w := by
  let w := oddScale (z 23)⁻¹ z
  let v := oddScale (z 15)⁻¹ (exchange z)
  have hv : ZeroRows v := zeroRows_oddScale _ _ hx
  have h23 : v 23 = w 23 := (inv_mul_cancel₀ hi).trans (inv_mul_cancel₀ hm).symm
  have h24 : v 24 = w 24 := by
    change (z 15)⁻¹*z 16=(z 23)⁻¹*z 24
    field_simp
    linear_combination hn
  have h25 : v 25 = w 25 := by
    change (z 15)⁻¹*z 17=(z 23)⁻¹*z 25
    field_simp
    linear_combination hf
  have h21 : v 21 = head21 w := by rw [head_eq21 v hv,head21,h23];rfl
  have h22 : v 22 = head22 w := by rw [head_eq22 v hv,head22,h23,h24];rfl
  have h26 : v 26 = head26 w := by rw [head_eq26 v hv,head26,h23,h24,h25];rfl
  have h27 : v 27 = head27 w := by rw [head_eq27 v hv,head27,h23,h24,h25];rfl
  change w 13=w 15*head21 w ∧ w 14=w 15*head22 w ∧
    w 16=w 15*w 24 ∧ w 17=w 15*w 25 ∧ w 18=w 15*head26 w ∧ w 19=w 15*head27 w
  rw [←h21,←h22,←h24,←h25,←h26,←h27]
  exact ⟨(mul_inv_cancel_left₀ hi (z 13)).symm,(mul_inv_cancel_left₀ hi (z 14)).symm,
    (mul_inv_cancel_left₀ hi (z 16)).symm,(mul_inv_cancel_left₀ hi (z 17)).symm,
    (mul_inv_cancel_left₀ hi (z 18)).symm,(mul_inv_cancel_left₀ hi (z 19)).symm⟩

theorem pair_support (w : QuarterRank.Source E) (hy : AlgebraicIndependent ℚ (baseOut w))
    (hw : ZeroRows w) (hm : w 23=1)
    (hu : w 7 = pairU (w 5) (w 1) (w 4) (w 24) (w 3) (w 0)/2)
    (hb : w 9 = pairB (w 5) (w 1) (w 4) (w 24) (w 3) (w 0) (w 25) (w 2)/8) :
    fullSupport (w 5) (w 1) (w 4) (w 24) (w 3) (w 0) (w 25) (w 2) (w 11) (w 12) := by
  intro p K h5 h1 h4 h24 h3 h0 h25 h2 h11 h12
  have h7 : w 7 ∈ K := by
    rw [hu]
    exact K.div_mem (pairU_mem K h5 h1 h4 h24 h3 h0) (K.natCast_mem 2)
  have h9 : w 9 ∈ K := by
    rw [hb]
    exact K.div_mem (pairB_mem K h5 h1 h4 h24 h3 h0 h25 h2) (K.natCast_mem 8)
  have h6 : w 6 ∈ K := by
    rw [oneSol6_eq w hw hm]
    exact oneSol6_mem K w h0 h1 h2 h3 h4 h5 h7 h24 h25
  have h8 : w 8 ∈ K := by
    rw [oneSol8_eq w hw hm]
    exact oneSol8_mem K w h0 h1 h2 h3 h4 h5 h7 h9 h24 h25
  have h10 : w 10 ∈ K := by
    rw [oneSol10_eq w hw hm]
    exact oneSol10_mem K w h0 h1 h2 h3 h4 h5 h7 h9 h24 h25
  apply eight_required w hy p
  exact baseSlots (fun i => w i ∈ K) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

omit [Algebra ℚ E] in
theorem pair_forced (w : QuarterRank.Source E) (hw : ZeroRows w) (hm' : w 23=1) (hi' : w 15 ≠ 0)
    (hcol : w 13=w 15*head21 w ∧ w 14=w 15*head22 w ∧
      w 16=w 15*w 24 ∧ w 17=w 15*w 25 ∧
      w 18=w 15*head26 w ∧ w 19=w 15*head27 w) :
    w 7=pairU (w 5) (w 1) (w 4) (w 24) (w 3) (w 0)/2 ∧
    w 9=pairB (w 5) (w 1) (w 4) (w 24) (w 3) (w 0) (w 25) (w 2)/8 := by
  obtain ⟨h13,h14,h16,h17,h18,h19⟩ := hcol
  have hu : w 7=pairU (w 5) (w 1) (w 4) (w 24) (w 3) (w 0)/2 := by
    have h := oneSol18_eq w hw hm'
    unfold oneSol18 at h
    rw [h18,h13,h14,h16,h17] at h
    unfold head21 head22 head26 at h
    rw [hm'] at h
    apply mul_left_cancel₀ hi'
    unfold pairU
    linear_combination -h/2
  have hb : w 9=pairB (w 5) (w 1) (w 4) (w 24) (w 3) (w 0) (w 25) (w 2)/8 := by
    have h := oneSol19_eq w hw hm'
    unfold oneSol19 at h
    rw [h19,h13,h14,h16,h17] at h
    unfold head21 head22 head27 at h
    rw [hm',oneSol6_eq w hw hm'] at h
    unfold oneSol6 at h
    rw [hu] at h
    apply mul_left_cancel₀ hi'
    unfold pairB
    unfold pairU at h
    linear_combination -h/4
  exact ⟨hu,hb⟩

#print axioms eight_required
#print axioms pair_columns
#print axioms pair_support
#print axioms pair_forced
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
