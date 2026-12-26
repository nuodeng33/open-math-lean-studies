module

public import TensorFrontiers.TR10.Negative
public import TensorFrontiers.TR10.Polarization

/-! The two least natural approximation budgets, using entrywise convergence over ℂ. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10


/-- The feasible ordinary budgets, in coordinates. -/
def ordinaryBudgets {d n : ℕ} (T : Tensor d n) : Set ℕ :=
  {r | ∃ z : ℕ → Fin r → Fin d → Fin n → ℂ, ∀ a : Fin d → Fin n,
    Tendsto (fun t => ∑ j, ∏ i, z t j i (a i)) atTop (𝓝 (T a))}

/-- The feasible symmetric budgets, with arbitrary complex coefficients. -/
def symmetricBudgets {d n : ℕ} (T : Tensor d n) : Set ℕ :=
  {r | ∃ w : ℕ → Fin r → ℂ, ∃ v : ℕ → Fin r → Fin n → ℂ, ∀ a : Fin d → Fin n,
    Tendsto (fun t => ∑ j, w t j * ∏ i, v t j (a i)) atTop (𝓝 (T a))}

theorem ordinary_iff {d n : ℕ} (T : Tensor d n) (r : ℕ) :
    r ∈ ordinaryBudgets T ↔ Border T r := by
  rw [border_iff]
  exact exists_congr (fun _ => tendsto_pi_nhds.symm)

theorem symmetric_iff {d n : ℕ} (T : Tensor d n) (r : ℕ) :
    r ∈ symmetricBudgets T ↔ SymBorder T r := by
  rw [symBorder_iff]
  constructor
  · rintro ⟨w,v,h⟩
    exact ⟨fun t => (w t,v t), tendsto_pi_nhds.mpr h⟩
  rintro ⟨z,h⟩
  exact ⟨fun t => (z t).1,fun t => (z t).2,tendsto_pi_nhds.mp h⟩

/-- A direct answer with both ranks attained as least natural budgets. -/
theorem least_rank_gap :
    ∃ T : Tensor 3 9215, Symmetric T ∧ Cubic.Concise T ∧
      IsLeast (ordinaryBudgets T) 9215 ∧
      ∃ s : ℕ, IsLeast (symmetricBudgets T) s ∧ 9215 < s ∧ s ≤ 36860 := by
  obtain ⟨T,ht,hc,hb,hs,_⟩ := exact_separation.2
  have ho : IsLeast (ordinaryBudgets T) 9215 :=
    ⟨(ordinary_iff T _).mpr ((hb _).mpr le_rfl), fun r hr =>
      (hb r).mp ((ordinary_iff T _).mp hr)⟩
  have hu : (36860 : ℕ) ∈ symmetricBudgets T :=
    (symmetric_iff T _).mpr (polarize ht ((hb 9215).mpr le_rfl))
  have hm : ∃ r, r ∈ symmetricBudgets T := ⟨36860,hu⟩
  have hmin : IsLeast (symmetricBudgets T) (Nat.find hm) :=
    ⟨Nat.find_spec hm, fun _ hr => Nat.find_min' hm hr⟩
  refine ⟨T,ht,hc,ho,_,hmin,?_,hmin.2 hu⟩
  exact lt_of_not_ge fun h => hs (((symmetric_iff T _).mp hmin.1).mono h)

/-- TR-10 with the arrays, the convergence in every entry, and the
two minima all displayed, independently of closure notation. -/
theorem answer :
    ¬ (∀ d n : ℕ, 3 ≤ d → 2 ≤ n →
    ∀ T : (Fin d → Fin n) → ℂ,
      (∀ (π : Equiv.Perm (Fin d)) (a : Fin d → Fin n), T (a ∘ π) = T a) →
      ∀ r s : ℕ,
        IsLeast {q : ℕ | ∃ z : ℕ → Fin q → Fin d → Fin n → ℂ, ∀ a : Fin d → Fin n,
          Tendsto (fun t => ∑ j, ∏ i, z t j i (a i)) atTop (𝓝 (T a))} r →
        IsLeast {q : ℕ | ∃ w : ℕ → Fin q → ℂ, ∃ v : ℕ → Fin q → Fin n → ℂ,
          ∀ a : Fin d → Fin n,
            Tendsto (fun t => ∑ j, w t j * ∏ i, v t j (a i)) atTop (𝓝 (T a))} s →
        r = s) := by
  intro he
  obtain ⟨T,ht,_,ho,s,hs,hlt,_⟩ := least_rank_gap
  exact hlt.ne (he 3 9215 le_rfl (by decide) T ht 9215 s ho hs)

end TensorFrontiers.TR10
