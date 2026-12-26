module

public import TensorFrontiers.TR19.Extension.Slices

/-!
# Invariance under an arbitrary permutation of tensor modes

A bijection between the axes induces a bijection on the dependent index
sets. Pulling back unit inputs preserves each contraction. Transporting
the threshold in both directions then preserves the optimal ratio.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19

variable {d e : ℕ}

/-- The two formats have the same dimensions after reordering their modes. -/
def ModePermutation (n : Fin d → ℕ) (m : Fin e → ℕ) : Prop :=
  ∃ σ : Fin d ≃ Fin e, ∀ i, n i = m (σ i)

namespace ModePermutation

variable {n : Fin d → ℕ} {m : Fin e → ℕ}

theorem symm (h : ModePermutation n m) : ModePermutation m n := by
  obtain ⟨σ,hσ⟩ := h
  exact ⟨σ.symm, fun i => by rw [hσ, Equiv.apply_symm_apply]⟩

theorem positive (h : ModePermutation n m) (hn : ∀ i, 0 < n i) : ∀ j, 0 < m j := by
  obtain ⟨σ,hσ⟩ := h
  intro j
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [← hσ]
  exact hn i

theorem prepend_left (h : ModePermutation n m) (a : ℕ) :
    ModePermutation (prepend a n) (prepend a m) := by
  obtain ⟨σ,hσ⟩ := h
  let τ := (finSuccEquiv d).trans ((Equiv.optionCongr σ).trans (finSuccEquiv e).symm)
  refine ⟨τ,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simp [τ, prepend]
  | succ j => simp [τ, prepend, hσ]

theorem transfer (h : ModePermutation n m) {t : ℝ} (ht : Cut n t) : Cut m t := by
  obtain ⟨σ,hσ⟩ := h
  obtain ⟨T,hT,hall⟩ := ht
  let E : Index n ≃ Index m := Equiv.piCongr σ (fun i => finCongr (hσ i))
  refine ⟨fun b => T (E.symm b), (E.symm.sum_comp (fun a => T a ^ 2)).trans hT, ?_⟩
  intro y hy
  let x : Inputs n := fun i j => y (σ i) (finCongr (hσ i) j)
  have hx : unitInputs n x := by
    intro i
    exact ((finCongr (hσ i)).sum_comp (fun j => y (σ i) j ^ 2)).trans (hy (σ i))
  have he (a : Index n) (i : Fin d) : E a (σ i) = finCongr (hσ i) (a i) :=
    Equiv.piCongr_apply_apply (W := fun i => Fin (n i)) (Z := fun j => Fin (m j))
      σ (fun i => finCongr (hσ i)) a i
  have hc : contract m (fun b => T (E.symm b)) y = contract n T x := by
    unfold contract
    rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Equiv.symm_apply_apply]
    rw [← σ.prod_comp]
    simp only [he]
    rfl
  rw [hc]
  exact hall x hx

theorem cut (h : ModePermutation n m) (t : ℝ) : Cut n t ↔ Cut m t :=
  ⟨h.transfer, h.symm.transfer⟩

theorem tau_eq (h : ModePermutation n m) (hn : ∀ i, 0 < n i) : tau n = tau m := by
  have hm := h.positive hn
  have he (t : ℝ) : tau n ^ 2 ≤ t ↔ tau m ^ 2 ≤ t := by
    rw [← cut_iff n hn, ← cut_iff m hm, h.cut]
  apply le_antisymm
  · exact (sq_le_sq₀ (tau_pos n hn).le (tau_pos m hm).le).mp ((he _).mpr le_rfl)
  · exact (sq_le_sq₀ (tau_pos m hm).le (tau_pos n hn).le).mp ((he _).mp le_rfl)

/-- Bring the chosen mode to the front, retaining an arbitrary tail. -/
theorem first (n : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    ∃ m : Fin d → ℕ, ModePermutation n (prepend (n i) m) := by
  let σ := Equiv.swap 0 i
  let m : Fin d → ℕ := fun j => n (σ j.succ)
  have he (j : Fin (d + 1)) : prepend (n i) m j = n (σ j) := by
    cases j using Fin.cases with
    | zero => simp [prepend, σ]
    | succ j => rfl
  exact ⟨m, σ.symm, fun j => by rw [he, Equiv.apply_symm_apply]⟩

end ModePermutation

end TensorFrontiers.TR19
