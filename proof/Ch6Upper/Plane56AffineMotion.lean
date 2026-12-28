module
public import Ch6Upper.Plane56Regular
public import Ch6Upper.Plane56History

@[expose] public section

/-! An exact program on history 56, transported through a nonzero dilation.
    The same gate pattern works on the whole neighborhood of the target. -/
namespace Ch6Upper.Plane56
open Filter Topology Polynomial MultiplicationBudget JetWords.LowPlane
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

def coordinates (p : ℝ[X]) : TargetSpace := fun i => p.coeff i.val

theorem determined {p q : ℝ[X]} (hp : Centered p) (hq : Centered q)
    (he : ∀ i : Fin 55, p.coeff i.val = q.coeff i.val) : p = q := by
  ext j
  by_cases h : j < 55
  · exact he ⟨j,h⟩
  by_cases a : j = 55
  · rw [a,hp.2.2,hq.2.2]
  by_cases b : j = 56
  · rw [b,hp.2.1,hq.2.1]
  rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (by omega)),
    coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt (by omega))]

theorem rows_coordinates {p : ℝ[X]} (hp : Centered p) : rowsPoly (coordinates p) = p :=
  determined (head_rows _) hp (low_rows (coordinates p))

theorem adjusted_centered (z : TargetSpace) (a b : ℝ) : Centered (adjusted z a b) := by
  obtain ⟨bound,monic,zero⟩ := output_head z
  have hl := (natDegree_C_mul_le a (L z)).trans (Word.dL z).le
  have hq := (natDegree_C_mul_le b (Q z)).trans (Word.dQ z).le
  unfold adjusted
  refine ⟨natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le bound
    (hl.trans (by decide))) (hq.trans (by decide)),?_,?_⟩
  · rw [coeff_add,coeff_add,monic,coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by decide : 5 < 56)),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by decide : 4 < 56)),add_zero,add_zero]
  · rw [coeff_add,coeff_add,zero,coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by decide : 5 < 55)),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by decide : 4 < 55)),add_zero,add_zero]

theorem Realized.history {q : ProgramParams} {y : TargetSpace} (h : Realized q y) :
    Word.Trace (inputs ℝ) Word.gates (rowsPoly y) := by
  rcases q with ⟨z,a,b,s⟩
  obtain ⟨hs,hk,_,_,hx,_⟩ := h
  change s ≠ 0 at hs
  have eq : adjusted z a b = normalized (rowsPoly y) s := by
    refine determined (adjusted_centered _ _ _) (centered_norm (head_rows y) hs) ?_
    intro i
    have e := congrFun hx i
    rw [normalized_coeff _ hs (by omega),low_rows]
    exact (eq_div_iff (pow_ne_zero _ hs)).mpr ((mul_comm _ _).trans e)
  have ht := Word.history z hk a b
  rw [eq] at ht
  have trace := (ht.dilate (inv_ne_zero hs)).smul (s^56)
  have he : s^56 • (normalized (rowsPoly y) s).comp (C s⁻¹ * X) = rowsPoly y := by
    ext j
    simp only [normalized,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,comp_C_mul_X_coeff,inv_pow]
    field_simp
  exact he ▸ trace

theorem regular_from_branches {p : ℝ[X]} (hp : Centered p) (hr : 0 < lowSize p)
    (hy : ∀ j : ℕ, 6 ≤ j → j ≤ 54 → |p.coeff j| ≤ (1/2^100) * (lowSize p/64)^(56-j))
    {pos neg : TargetSpace → TargetSpace} {δ₁ δ₂ : ℝ}
    (h₁ : ChartBranch Pos.point pos δ₁) (h₂ : ChartBranch Neg.point neg δ₂) :
    Word.Trace (inputs ℝ) Word.gates p ∧
    ∃ f : TargetSpace → ProgramParams, DifferentiableAt ℝ f (coordinates p) ∧
      Function.Surjective (fderiv ℝ finalImage (f (coordinates p))) ∧
      ∀ᶠ y in 𝓝 (coordinates p), finalImage (f y) = y ∧
        Word.Trace (inputs ℝ) Word.gates (rowsPoly y) := by
  have small : Small (high (coordinates p)) (side (coordinates p)) := by
    intro i
    have h := hy (54-i.val) (by omega) (by omega)
    rw [show 56-(54-i.val) = weight i by unfold weight; omega] at h
    exact h
  obtain ⟨_,_,_,root⟩ := find_root (x:=coordinates p) hr small h₁ h₂
  obtain ⟨f,df,solves,onto⟩ := root.regular
  have now := solves.self_of_nhds.history
  rw [rows_coordinates hp] at now
  exact ⟨now,f,df,onto,solves.mono (fun _ h => ⟨h.2.2.2.2.1,h.history⟩)⟩

#print axioms Realized.history
#print axioms regular_from_branches
end
end Ch6Upper.Plane56
