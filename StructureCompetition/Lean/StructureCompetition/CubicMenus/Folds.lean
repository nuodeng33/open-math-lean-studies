module

public import StructureCompetition.MatrixPolynomial.CoefficientStability
public import StructureCompetition.MatrixPolynomial.MaximalWords

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

/-- The two turning points exhaust the derivative bound. -/
theorem cubic_extrema (ha : 0 < a) : (cubicPoly a).numExtr = 2 := by
  have hd : (cubicPoly a).p.natDegree = 3 := by
    dsimp [cubicPoly]
    compute_degree!
  rw [max_tau_all_extrema _ (by rw [cubicPoly_pos_tau ha,hd]),hd]

theorem cubic_critical_values (ha : 0 < a) (i : Fin (cubicPoly a).numExtr) :
    criticalValues (cubicPoly a) i = if i.val = 0 then 2*a^3 else -(2*a^3) := by
  have hn := cubic_extrema ha
  have ht (j : Fin (cubicPoly a).numExtr) :
      (cubicPoly a).extrPt j = -a ∨ (cubicPoly a).extrPt j = a := by
    have hder := ((cubicPoly a).extrPt_mem j).deriv_eq_zero
    rw [((cubicPoly a).p.hasDerivAt _).deriv] at hder
    simp [cubicPoly, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X] at hder
    change 3 * ((cubicPoly a).extrPt j)^2 - 3 * a^2 = 0 at hder
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp
      (show ((cubicPoly a).extrPt j)^2 = a^2 by linarith)).symm
  have hlt := (cubicPoly a).extrPt_strictMono
    (show (⟨0,by omega⟩ : Fin (cubicPoly a).numExtr) < ⟨1,by omega⟩ from
      Fin.mk_lt_mk.mpr zero_lt_one)
  have h : (cubicPoly a).extrPt ⟨0,by omega⟩ = -a ∧
      (cubicPoly a).extrPt ⟨1,by omega⟩ = a := by
    rcases ht ⟨0,by omega⟩ with h₀|h₀ <;> rcases ht ⟨1,by omega⟩ with h₁|h₁ <;>
      constructor <;> linarith
  unfold criticalValues
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0,show i = ⟨0,by omega⟩ from Fin.ext h0,h.1]
    simp [cubicPoly]
    ring
  · rw [ite_eq_right h0,show i = ⟨1,by omega⟩ from Fin.ext (by dsimp; omega),h.2]
    simp [cubicPoly]
    ring

/-- Left, middle, right, expressed by which side is unconstrained. -/
theorem cubic_band (ha : 0 < a) (k : Fin ((cubicPoly a).numExtr+1)) (z δ : ℝ) :
    branchBand (criticalValues (cubicPoly a)) k z δ ↔
    (k.val ≠ 2 → z ≤ 2*a^3 + δ) ∧ (k.val ≠ 0 → -(2*a^3 + δ) ≤ z) := by
  have hn := cubic_extrema ha
  have hb : 0 < 2*a^3 := by positivity
  unfold branchBand
  rcases show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 by omega with h|h|h
  · rw [dite_eq_left h,dite_eq_left (by omega)]
    simp [cubic_critical_values ha,h]
  · rw [dite_eq_right (by omega),dite_eq_left (by omega)]
    simp [cubic_critical_values ha,h]
    constructor
    · rintro ⟨h₁,h₂⟩
      rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> constructor <;> linarith
    · rintro ⟨h₁,h₂⟩
      exact ⟨Or.inr (by linarith),Or.inl (by linarith)⟩
  · rw [dite_eq_right (by omega),dite_eq_right (by omega)]
    simp [cubic_critical_values ha,h,hn]
    constructor <;> intro hl <;> linarith

theorem mem_cubic_range (ha : 0 < a) (k : Fin ((cubicPoly a).numExtr+1)) (z : ℝ) :
    z ∈ ((cubicPoly a).closedRange k).toSet ↔
      (k.val ≠ 2 → z ≤ 2*a^3) ∧ (k.val ≠ 0 → -(2*a^3) ≤ z) := by
  rw [← branchBand_zero,cubic_band ha,add_zero]

lemma mem_cubic_openRange (ha : 0 < a) (k : Fin ((cubicPoly a).numExtr+1))
    {z : ℝ} (hlo : -(2*a^3) < z) (hhi : z < 2*a^3) :
    z ∈ openRange (cubicPoly a) k := by
  have hb : 0 < 2*a^3 := by positivity
  have hm : 2*a^3 ∈ ((cubicPoly a).closedRange k).toSet :=
    (mem_cubic_range ha k _).mpr ⟨fun _ => le_rfl,fun _ => by linarith⟩
  obtain ⟨x,hx,hzx⟩ := exists_mem_openRange_gt (cubicPoly a) k
    ((EReal.coe_lt_coe_iff.mpr hhi).trans_le hm.2)
  exact mem_openRange_of_between_closedRange (cubicPoly a) k
    ((mem_cubic_range ha k (-(2*a^3))).mpr ⟨fun _ => by linarith,fun _ => le_rfl⟩)
    hx (.inl ⟨hlo,hzx⟩)

theorem cubic_all_words (ha : 0 < a) (w : Fin n → Fin ((cubicPoly a).numExtr+1)) :
    IsFeasibleWord (cubicPoly a) w := by
  rw [isFeasibleWord_iff_exists_strictMono]
  let d : ℝ := 2*a^3 / (n+1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨fun i => (i.val : ℝ)*d, ?_, fun i => mem_cubic_openRange ha _ ?_ ?_⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hd
  · exact lt_of_lt_of_le (neg_neg_of_pos (by positivity)) (by positivity)
  · have hit : (i.val : ℝ) < (n : ℝ) + 1 := by exact_mod_cast i.isLt.trans (Nat.lt_succ_self _)
    calc
      _ < ((n : ℝ)+1)*d := mul_lt_mul_of_pos_right hit hd
      _ = 2*a^3 := mul_div_cancel₀ _ (by positivity)

/-- Actual robust components, with no word admissibility hypotheses. -/
theorem cubic_component_count (𝕜 : Type*) [RCLike 𝕜] (ha : 0 < a) (n : ℕ) :
    Nat.card (ConnectedComponents (robustLocus
      (matPoly (𝕜 := 𝕜) (n := n) (cubicPoly a)))) = 3^n := by
  let P := cubicPoly a
  have he : Function.Bijective
      (componentWord (𝕜 := 𝕜) (n := n) P) := by
    constructor
    · intro x y h
      exact (componentWord_bijective P).1 (Subtype.ext h)
    · intro w
      obtain ⟨c,hc⟩ := (componentWord_bijective (𝕜 := 𝕜) P).2 ⟨w,cubic_all_words ha w⟩
      exact ⟨c,congrArg Subtype.val hc⟩
  rw [Nat.card_congr (Equiv.ofBijective _ he),Nat.card_eq_fintype_card,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,show P.numExtr = 2 from cubic_extrema ha]

end StructureCompetition.CubicMenus
