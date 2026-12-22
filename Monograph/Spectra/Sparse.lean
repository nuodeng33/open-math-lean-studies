module

public import Spectra.Locus

/-! The five-product spectrum controls the individual costs of almost all the new six-product degrees. -/
@[expose] public section

namespace MultiplicationBudget.Spectra
open Polynomial AlgebraicBoundary

theorem exact_at_power {r : ℕ} (h : Computes (inputs ℝ) 6 (X^r)) :
    (exactOutputs 6 r).Nonempty := by
  refine ⟨fun i => (X^r:ℝ[X]).coeff i.val,?_,X^r,6,le_rfl,h,natDegree_X_pow r,fun _ => rfl⟩
  simp

theorem five (K : Type*) [Field K] (r : ℕ) :
    (∃ p : K[X], p.natDegree = r ∧ ∃ k ≤ 5, Computes (inputs K) k p) ↔
      r ≤ 18 ∨ r = 20 ∨ r = 24 ∨ r = 32 := by
  rw [possible_iff K (by decide : 5 ≤ 6)]
  norm_num [allowedSix]
  omega

theorem below_six {r m : ℕ} {p : ℝ[X]} (h : Computes (inputs ℝ) m p)
    (hm : m ≤ 5) (hp : p.natDegree = r) : r ≤ 18 ∨ r = 20 ∨ r = 24 ∨ r = 32 :=
  (five ℝ r).mp ⟨p,hp,m,hm,h⟩

theorem no_lower_dense {r : ℕ} (hr : 20 < r) : ¬DenseAt 5 r := by
  intro h
  have hi := (D_greatest 5).2 (of_dense h)
  rw [OneHole.D_five] at hi
  exact hr.not_ge hi

/-- A real-open set distinguished from the closure of *all* exact-degree outputs at lower budget. -/
theorem high_open {r : ℕ} (hr : 20 < r) (hu : Universal 6 r) :
    ∃ U : Set (Fin (r+1) → ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ exactOutputs 6 r ∧
      Disjoint U (closure (exactOutputs 5 r)) ∧
      ∀ p : ℝ[X], p.natDegree = r → (fun i : Fin (r+1) => p.coeff i.val) ∈ U →
        IsLeast {k | Computes (inputs ℝ) k p} 6 := by
  let U : Set (Fin (r+1) → ℝ) :=
    {v | v (Fin.last r) ≠ 0} \ closure (exactOutputs 5 r)
  have op : IsOpen {v : Fin (r+1) → ℝ | v (Fin.last r) ≠ 0} :=
    isOpen_ne_fun (continuous_apply (Fin.last r)) continuous_const
  have h := no_lower_dense hr
  unfold DenseAt at h
  push Not at h
  obtain ⟨v,hv,hmiss⟩ := h
  refine ⟨U,op.sdiff isClosed_closure,⟨v,hv,hmiss⟩,?_,Set.disjoint_sdiff_left,?_⟩
  · rw [locus hu]
    exact fun _ hh => hh.1
  intro p hp hu'
  refine ⟨hu p hp,fun k hk => ?_⟩
  by_contra! h
  exact hu'.2 (subset_closure (show (fun i : Fin (r+1) => p.coeff i.val) ∈ exactOutputs 5 r
    from ⟨hu'.1,p,k,by omega,hk,hp,fun _ => rfl⟩))

end MultiplicationBudget.Spectra
