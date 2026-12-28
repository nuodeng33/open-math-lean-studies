module
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

@[expose] public section
namespace MF25.SevenFlag
open Set Topology
noncomputable section

theorem real_rational_poly_nonzero_dense {n : ℕ}
    (p : MvPolynomial (Fin n) ℚ) (hp : p ≠ 0) :
    Dense {x : Fin n → ℝ | MvPolynomial.aeval x p ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  by_contra hn
  have hz : ∀ y ∈ U, MvPolynomial.aeval y p = 0 := by
    intro y hy
    by_contra h
    exact hn ⟨y, hy, h⟩
  obtain ⟨e,he,hb⟩ := Metric.isOpen_iff.mp hU x hx
  have hpmap : MvPolynomial.map (algebraMap ℚ ℝ) p = 0 := by
    apply MvPolynomial.funext_set (fun i => Ioo (x i-e) (x i+e))
      (fun i => Ioo_infinite (by linarith))
    intro y hy
    have hball : y ∈ Metric.ball x e := by
      rw [ball_pi x he]
      intro i hi
      change y i ∈ Metric.ball (x i) e
      rw [Real.ball_eq_Ioo]
      exact hy i hi
    rw [MvPolynomial.eval_map, map_zero]
    exact hz y (hb hball)
  exact hp ((MvPolynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective (algebraMap ℚ ℝ)))
    (by simpa only [map_zero] using hpmap))

theorem dense_rationally_independent_real_coefficients (n : ℕ) :
    Dense {x : Fin n → ℝ | AlgebraicIndependent ℚ x} := by
  let P := {p : MvPolynomial (Fin n) ℚ // p ≠ 0}
  let _ : Countable (MvPolynomial (Fin n) ℚ) :=
    (AddMonoidAlgebra.coeff_injective (R := ℚ) (M := Fin n →₀ ℕ)).countable
  let _ : Countable P := Subtype.val_injective.countable
  let U : P → Set (Fin n → ℝ) := fun p => {x | MvPolynomial.aeval x p.val ≠ 0}
  have ho (p : P) : IsOpen (U p) := by
    have hc : Continuous (fun x : Fin n → ℝ => MvPolynomial.aeval x p.val) := by
      have h : (fun x : Fin n → ℝ => MvPolynomial.aeval x p.val) =
          fun x => MvPolynomial.eval x (MvPolynomial.map (algebraMap ℚ ℝ) p.val) := by
        funext x
        rw [MvPolynomial.eval_map]
        rfl
      rw [h]
      exact MvPolynomial.continuous_eval _
    exact isOpen_ne_fun hc continuous_const
  have hd (p : P) : Dense (U p) := real_rational_poly_nonzero_dense p.val p.property
  have h := dense_iInter_of_isOpen ho hd
  apply h.mono
  intro x hx
  rw [mem_iInter] at hx
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hn
  exact hx ⟨p,hn⟩ hp

#print axioms real_rational_poly_nonzero_dense
#print axioms dense_rationally_independent_real_coefficients
end
end MF25.SevenFlag
