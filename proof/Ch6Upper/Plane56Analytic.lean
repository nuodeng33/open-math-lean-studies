module

public import Ch6Upper.Plane56Chart

/-! Analyticity of the centered coefficient map in the original 55 parameters. -/
@[expose] public section
namespace Ch6Upper.Plane56
open Polynomial MultiplicationBudget Ch6Upper.Dyadic224 Ch6Upper.Eight55
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

theorem chart_analytic (z : VecN 55) : AnalyticAt ℝ chart z := by
  have hcoord : ∀ j : Fin 55, AnalyticAt ℝ (fun w : VecN 55 => w j) z :=
    fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 55 => ℝ) j).analyticAt z
  have hXpow : ∀ m : ℕ, PolyAnalyticAt 55 (fun _ : VecN 55 => (X : ℝ[X]) ^ m) z :=
    fun m => polyAnalyticAt_const _ _
  have hQ_a : PolyAnalyticAt 55 Q z :=
    polyAnalyticAt_add (hXpow 4) (polyAnalyticAt_C_mul (hcoord 0) (hXpow 3))
  have hL_a : PolyAnalyticAt 55 L z :=
    polyAnalyticAt_add (hXpow 5) (polyAnalyticAt_C_mul (hcoord 1) (hXpow 3))
  have he : AnalyticAt ℝ (fun w : VecN 55 => eighth (w 0) (w 1) (w 2)) z :=
    ((analyticAt_const.mul (hcoord 1)).sub ((hcoord 0).pow 2)).sub
      ((hcoord 2).mul ((hcoord 2).add (hcoord 0)))
  have hH_a : PolyAnalyticAt 55 H z := by
    unfold H Hpoly
    exact polyAnalyticAt_add
      (polyAnalyticAt_add
        (polyAnalyticAt_add
          (polyAnalyticAt_add
            (polyAnalyticAt_add (hXpow 10) (polyAnalyticAt_C_mul (hcoord 0).neg (hXpow 9)))
            (polyAnalyticAt_C_mul he (hXpow 8)))
          (polyAnalyticAt_C_mul (hcoord 3) (hXpow 7)))
        (polyAnalyticAt_C_mul (hcoord 4) (hXpow 6)))
      (polyAnalyticAt_C_mul (hcoord 5) (hXpow 3))
  have hW_a : ∀ P ∈ ([L, Q, fun _ => X ^ 2, fun _ => X] : List (VecN 55 → ℝ[X])),
      PolyAnalyticAt 55 P z := by
    intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hL_a
    · exact hQ_a
    · exact hXpow 2
    · simpa using hXpow 1
  have hV_a : ∀ P ∈ ([H, L, Q, fun _ => X ^ 2, fun _ => X] : List (VecN 55 → ℝ[X])),
      PolyAnalyticAt 55 P z := by
    intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | hrest
    · exact hH_a
    · exact hW_a P (by simpa using hrest)
  have hI_a : PolyAnalyticAt 55 I z :=
    polyAnalyticAt_add hH_a (polyAnalyticAt_rLin
      [fun w => w 6, fun w => w 7, fun w => w 8, fun w => w 9]
      [L, Q, fun _ => X ^ 2, fun _ => X]
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> exact hcoord _)
      hW_a)
  have hSmall : ∀ P ∈ ([fun _ => X ^ 2, fun _ => X] : List (VecN 55 → ℝ[X])),
      PolyAnalyticAt 55 P z := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl
    · exact hXpow 2
    · simpa using hXpow 1
  have hJ_a : PolyAnalyticAt 55 J z :=
    polyAnalyticAt_add hQ_a (polyAnalyticAt_rLin
      [fun w => w 10, fun w => w 11]
      [fun _ => X ^ 2, fun _ => X]
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> exact hcoord _)
      hSmall)
  have hT_a : PolyAnalyticAt 55 T z := polyAnalyticAt_mul hI_a hJ_a
  have hM_a : PolyAnalyticAt 55 M z :=
    polyAnalyticAt_add hT_a (polyAnalyticAt_rLin
      [fun w => w 12, fun w => w 13, fun w => w 14, fun w => w 15, fun w => w 16]
      [H, L, Q, fun _ => X ^ 2, fun _ => X]
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hV_a)
  have hR_a : PolyAnalyticAt 55 R z :=
    polyAnalyticAt_add hH_a (polyAnalyticAt_rLin
      [fun w => w 17, fun w => w 18, fun w => w 19, fun w => w 20]
      [L, Q, fun _ => X ^ 2, fun _ => X]
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;> exact hcoord _)
      hW_a)
  have hN_a : PolyAnalyticAt 55 N z :=
    polyAnalyticAt_rLin
      [fun w => w 21, fun w => w 22, fun w => w 23, fun w => w 24, fun w => w 25]
      [H, L, Q, fun _ => X ^ 2, fun _ => X]
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hV_a
  have hK_a : PolyAnalyticAt 55 K z :=
    polyAnalyticAt_rLin
      [fun w => w 26, fun w => w 27, fun w => w 28, fun w => w 29, fun w => w 30]
      [H, L, Q, fun _ => X ^ 2, fun _ => X]
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hV_a
  have hA_a : PolyAnalyticAt 55 A z := by
    unfold A
    simp only [sq]
    exact polyAnalyticAt_add
      (polyAnalyticAt_sub (polyAnalyticAt_mul hM_a hM_a) (polyAnalyticAt_mul hN_a hN_a))
      (polyAnalyticAt_C_mul (hcoord 31)
        (polyAnalyticAt_sub (polyAnalyticAt_mul hR_a hR_a) (polyAnalyticAt_mul hK_a hK_a)))
  have hB_a : PolyAnalyticAt 55 B z := polyAnalyticAt_sub
    (polyAnalyticAt_mul hM_a hR_a) (polyAnalyticAt_mul hN_a hK_a)
  have hw8 : ∀ P ∈ ([B, T, H, L, Q, fun _ => X ^ 2, fun _ => X, fun _ => 1] : List (VecN 55 → ℝ[X])),
      PolyAnalyticAt 55 P z := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hB_a
    · exact hT_a
    · exact hH_a
    · exact hL_a
    · exact hQ_a
    · exact hXpow 2
    · simpa using hXpow 1
    · exact polyAnalyticAt_const _ _
  have hw7 : ∀ P ∈ ([B, T, H, L, Q, fun _ => X ^ 2, fun _ => X] : List (VecN 55 → ℝ[X])),
      PolyAnalyticAt 55 P z := by
    intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hB_a
    · exact hT_a
    · exact hH_a
    · exact hL_a
    · exact hQ_a
    · exact hXpow 2
    · simpa using hXpow 1
  have hF_a : PolyAnalyticAt 55 F z :=
    polyAnalyticAt_add hA_a (polyAnalyticAt_rLin
      [fun w => w 32, fun w => w 33, fun w => w 34, fun w => w 35, fun w => w 36, fun w => w 37, fun w => w 38, fun w => w 39]
      [B, T, H, L, Q, fun _ => X ^ 2, fun _ => X, fun _ => 1]
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hw8)
  have hG_a : PolyAnalyticAt 55 G z :=
    polyAnalyticAt_add hA_a (polyAnalyticAt_rLin
      [fun w => w 40, fun w => w 41, fun w => w 42, fun w => w 43, fun w => w 44, fun w => w 45, fun w => w 46]
      [B, T, H, L, Q, fun _ => X ^ 2, fun _ => X]
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hw7)
  have houtput_a : PolyAnalyticAt 55 output z :=
    polyAnalyticAt_add (polyAnalyticAt_mul hF_a hG_a) (polyAnalyticAt_rLin
      [fun w => w 47, fun w => w 48, fun w => w 49, fun w => w 50, fun w => w 51, fun w => w 52, fun w => w 53, fun w => w 54]
      [B, T, H, L, Q, fun _ => X ^ 2, fun _ => X, fun _ => 1]
      (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcoord _)
      hw8)
  exact analyticAt_pi_iff.mpr fun i => houtput_a i.val

#print axioms chart_analytic
end
end Ch6Upper.Plane56
