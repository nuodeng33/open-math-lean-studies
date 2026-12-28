module

public import Connections.OneHoleRoot

/-! One missing pivot, TWO-HOLES.md §§1, 2, 5. Clear the parameter
at infinity with t = 1/u. At t = 0 the normalized discriminant is
r₉²/28. We keep the next-to-leading coefficient of J arbitrary. -/

public section

namespace MultiplicationBudget.OneHole
open Polynomial Filter Topology
noncomputable section

structure Data (J R : ℝ[X]) where
  u : ℝ
  a : ℝ
  b : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ
  c₅ : ℝ
  pos : 0 < u
  row9 : J.coeff 9 + u * R.coeff 9 = 2*c₁
  row8 : J.coeff 8 + u * R.coeff 8 = 2*c₂ + c₁^2
  row7 : J.coeff 7 + u * R.coeff 7 = 2*c₃ + 2*c₁*c₂
  row6 : J.coeff 6 + u * R.coeff 6 = 2*c₄ + 2*c₁*c₃ + c₂^2
  row5 : J.coeff 5 + u * R.coeff 5 = 2*c₅ + 2*c₁*c₄ + 2*c₂*c₃
  rem : J.coeff 3 + u * R.coeff 3 - (2*c₂*c₅ + 2*c₃*c₄) =
    a * (J.coeff 4 + u * R.coeff 4 - (2*c₁*c₅ + 2*c₂*c₄ + c₃^2))
  hole : c₂ = a*c₁ + b
  sign : 0 < 2*(b + a*(J.coeff 9/2)) + (J.coeff 9/2)^2 - J.coeff 8

private def c₁ (J R : ℝ[X]) (t : ℝ) : ℝ := (J.coeff 9*t + R.coeff 9)/2
private def c₂ (J R : ℝ[X]) (t : ℝ) : ℝ := (J.coeff 8*t^2 + R.coeff 8*t - (c₁ J R t)^2)/2
private def c₃ (J R : ℝ[X]) (t : ℝ) : ℝ := (J.coeff 7*t^3 + R.coeff 7*t^2 - 2*c₁ J R t*c₂ J R t)/2
private def c₄ (J R : ℝ[X]) (t : ℝ) : ℝ := (J.coeff 6*t^4 + R.coeff 6*t^3 - 2*c₁ J R t*c₃ J R t - (c₂ J R t)^2)/2
private def c₅ (J R : ℝ[X]) (t : ℝ) : ℝ := (J.coeff 5*t^5 + R.coeff 5*t^4 - 2*c₁ J R t*c₄ J R t - 2*c₂ J R t*c₃ J R t)/2
private def w₄ (J R : ℝ[X]) (t : ℝ) : ℝ := J.coeff 4*t^6 + R.coeff 4*t^5 -
    (2*c₁ J R t*c₅ J R t + 2*c₂ J R t*c₄ J R t + (c₃ J R t)^2)
private def w₃ (J R : ℝ[X]) (t : ℝ) : ℝ := J.coeff 3*t^7 + R.coeff 3*t^6 - (2*c₂ J R t*c₅ J R t + 2*c₃ J R t*c₄ J R t)
private def A (J R : ℝ[X]) (t : ℝ) : ℝ := w₃ J R t / w₄ J R t
private def B (J R : ℝ[X]) (t : ℝ) : ℝ := c₂ J R t - A J R t*c₁ J R t
private def D (J R : ℝ[X]) (t : ℝ) : ℝ := 2*(B J R t + A J R t*t*(J.coeff 9/2)) + (t*(J.coeff 9/2))^2 - J.coeff 8*t^2

private theorem endpoint (J R : ℝ[X]) (h : R.coeff 9 ≠ 0) :
    w₄ J R 0 ≠ 0 ∧ 0 < D J R 0 := by
  let r := R.coeff 9
  have hr : r ≠ 0 := h
  have z₁ : c₁ J R 0 = r/2 := by simp [c₁,r]
  have z₂ : c₂ J R 0 = -r^2/8 := by unfold c₂; rw [z₁]; ring
  have z₃ : c₃ J R 0 = r^3/16 := by unfold c₃; rw [z₁,z₂]; ring
  have z₄ : c₄ J R 0 = -5*r^4/128 := by unfold c₄; rw [z₁,z₂,z₃]; ring
  have z₅ : c₅ J R 0 = 7*r^5/256 := by unfold c₅; rw [z₁,z₂,z₃,z₄]; ring
  have w₄z : w₄ J R 0 = -21*r^6/512 := by unfold w₄; rw [z₁,z₂,z₃,z₄,z₅]; ring
  have w₃z : w₃ J R 0 = 3*r^7/256 := by unfold w₃; rw [z₂,z₃,z₄,z₅]; ring
  have nw : w₄ J R 0 ≠ 0 := by rw [w₄z]; positivity
  have az : A J R 0 = -2*r/7 := by unfold A; rw [w₃z, w₄z]; field_simp; ring
  have dz : D J R 0 = r^2/28 := by unfold D B; rw [az, z₂, z₁]; ring
  have pd : 0 < D J R 0 := by rw [dz]; positivity
  exact ⟨nw,pd⟩

private theorem select (J R : ℝ[X]) (h : R.coeff 9 ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ w₄ J R t ≠ 0 ∧ 0 < D J R t := by
  obtain ⟨nw,pd⟩ := endpoint J R h
  have hc₁ : Continuous (c₁ J R) := by unfold c₁; fun_prop
  have hc₂ : Continuous (c₂ J R) := by unfold c₂; fun_prop
  have hc₃ : Continuous (c₃ J R) := by unfold c₃; fun_prop
  have hc₄ : Continuous (c₄ J R) := by unfold c₄; fun_prop
  have hc₅ : Continuous (c₅ J R) := by unfold c₅; fun_prop
  have hw₄ : Continuous (w₄ J R) := by unfold w₄; fun_prop
  have hw₃ : Continuous (w₃ J R) := by unfold w₃; fun_prop
  have ha : ContinuousAt (A J R) 0 := hw₃.continuousAt.div hw₄.continuousAt nw
  have hd : ContinuousAt (D J R) 0 := by unfold D B; fun_prop
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), w₄ J R t ≠ 0 ∧ 0 < D J R t :=
    (hw₄.continuousAt.eventually_ne nw).and (continuousAt_const.eventually_lt hd pd)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ev
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have hmem : t ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hε
  exact ⟨t,ht,hball hmem⟩

theorem data_exists (J R : ℝ[X]) (h : R.coeff 9 ≠ 0) : Nonempty (Data J R) := by
  obtain ⟨t,ht,hw,hp⟩ := select J R h
  refine ⟨⟨1/t, A J R t/t, B J R t/t^2, c₁ J R t/t, c₂ J R t/t^2, c₃ J R t/t^3,
    c₄ J R t/t^4, c₅ J R t/t^5, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold c₁
    field_simp
  · unfold c₂
    field_simp
    ring
  · unfold c₃
    field_simp
    ring
  · unfold c₄
    field_simp
    ring
  · unfold c₅
    field_simp
    ring
  · have ratio : w₃ J R t = A J R t * w₄ J R t := (div_mul_cancel₀ _ hw).symm
    unfold w₃ w₄ at ratio
    field_simp
    linear_combination ratio
  · unfold B
    field_simp
    ring
  · apply (mul_lt_mul_iff_left₀ (show 0 < t^2 by positivity)).mp
    rw [zero_mul]
    convert hp using 1
    unfold D
    field_simp

end
end MultiplicationBudget.OneHole
