module

public import ComplexChart.Principal
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Group.Constructions

/-! Pass from real local coverage to algebraic dominance over the complex numbers and to dense complex outputs. -/
@[expose] public section
namespace MultiplicationBudget.ComplexChart
open Filter Topology MvPolynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {r : ℕ} {σ : Type*}

theorem real_open_injective (P : Fin r → MvPolynomial σ ℂ)
    (z : Fin r → ℝ) (h : ∀ᶠ w in 𝓝 z, (fun i => (w i : ℂ)) ∈ Set.range (points P)) :
    Function.Injective (aeval P : MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial σ ℂ) := by
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp h
  rw [ball_pi z hδ] at hh
  intro p q hpq
  apply MvPolynomial.funext_set (fun i => Complex.ofReal '' Metric.ball (z i) δ) _
  · intro v hv
    rw [Set.mem_univ_pi] at hv
    choose w hw he using hv
    obtain ⟨x,hx⟩ := hh (Set.mem_univ_pi.mpr hw)
    have h' : points P x = v := hx.trans (funext he)
    rw [← h',substitute,substitute,hpq]
  · intro i
    exact Set.Infinite.image Complex.ofReal_injective.injOn
      (infinite_of_mem_nhds _ (Metric.ball_mem_nhds (z i) hδ))

theorem dense_principal (u : MvPolynomial (Fin r) ℂ) (hu : u ≠ 0) :
    Dense {v : Fin r → ℂ | eval v u ≠ 0} := by
  refine Metric.dense_iff.mpr fun z δ hδ => ?_
  by_contra h
  apply hu
  apply MvPolynomial.funext_set (fun i => Metric.ball (z i) δ) _
  · intro v hv
    rw [map_zero]
    by_contra hv'
    exact h ⟨v,by rwa [ball_pi z hδ],hv'⟩
  · intro i
    exact infinite_of_mem_nhds _ (Metric.ball_mem_nhds (z i) hδ)

theorem dense_exact_outputs [Finite σ] (P : Fin r → MvPolynomial σ ℂ)
    (z : Fin r → ℝ) (h : ∀ᶠ w in 𝓝 z, (fun i => (w i : ℂ)) ∈ Set.range (points P))
    (top : Fin r) :
    ∃ u : MvPolynomial (Fin r) ℂ, u ≠ 0 ∧
      Dense {v : Fin r → ℂ | eval v u ≠ 0} ∧
      ∀ v, eval v u ≠ 0 → v top ≠ 0 ∧ v ∈ Set.range (points P) := by
  obtain ⟨q,hq,h⟩ := principal_in_range P (real_open_injective P z h)
  have hn := mul_ne_zero (X_ne_zero top) hq
  refine ⟨X top * q,hn,dense_principal _ hn,fun v hv => ?_⟩
  rw [map_mul,eval_X] at hv
  exact ⟨left_ne_zero_of_mul hv,h _ (right_ne_zero_of_mul hv)⟩

end
end MultiplicationBudget.ComplexChart
