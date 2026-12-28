module

public import MatrixCertificates.MultiplicationThirtyModel
public import MatrixCertificates.Degree30Membership

@[expose] public section

namespace MultiplicationBudget.Degree30
open Polynomial

theorem coverage_from_chart
    (covers : ∀ y : Vec, (∀ i, |target i - y i| ≤ eta) →
      ∃ u : Fin 35 → ℝ, chart u = y)
    (p : ℝ[X]) (hp : p.natDegree = 30) :
    Computes (inputs ℝ) 6 p := by
  have eta_pos : 0 < eta := by
    norm_num [eta, etaRaw, MatrixCertificates.Dyadic.scale]
  have nonzero : p ≠ 0 := by intro h; simp [h] at hp
  apply exact_coverage_of_local_monomial eta_pos ?_ p hp nonzero
  intro q hd close
  let y : Vec := fun i => q.coeff i.val
  have ht (i : Fin 31) : target i = (X^30 : ℝ[X]).coeff i.val := by
    simp only [target, coeff_X_pow]
    by_cases eq : i = 30
    · subst i; norm_num
    · have ne : i.val ≠ 30 := fun h => eq (Fin.ext h)
      simp [eq, ne]
  obtain ⟨u,hu⟩ := covers y (fun i => by
    rw [ht, abs_sub_comm]
    exact close _ (by have := i.isLt; omega))
  have hpoly := chart_matches (p := u) hd (fun i => congrFun hu i)
  exact hpoly ▸ chart_computes u

end MultiplicationBudget.Degree30
