import NormColumns

namespace NormTensor

open Finset
noncomputable section

variable {k n : ℕ} {R : Type*} [CommRing R]

def block (x : Word k n) : Coeff k n R := by
  classical
  exact fun y => if h : ∃ σ, Match x y σ then
      ((Equiv.Perm.sign (Classical.choose h) : ℤ) : R) else 0

theorem block_of_match {x y : Word k n} {σ : Equiv.Perm (Fin k)}
    (h : Match x y σ) : block x y = ((Equiv.Perm.sign σ : ℤ) : R) := by
  classical
  have e : ∃ τ, Match x y τ := ⟨_,h⟩
  unfold block
  rw [dite_eq_left e, match_unique _ _ (Classical.choose_spec e) h]

theorem match_of_ne {x y : Word k n} (h : (block x y : R) ≠ 0) :
    ∃ σ, Match x y σ := by
  classical
  by_contra hn
  exact h (by rw [block,dite_eq_right hn])

theorem block_diag (x : Word k n) : (block x x : R) = 1 := by
  have h : Match x x 1 := fun _ => ⟨rfl,rfl⟩
  rw [block_of_match h]
  simp

theorem block_before {x y : Word k n} (h : Lattice x) (e : toLex y < toLex x) :
    (block x y : R) = 0 := by
  by_contra hn
  obtain ⟨σ,hs⟩ := match_of_ne hn
  exact (not_lt.mpr (match_order hs h)) e

theorem pair_partner {x y : Word k n} {σ : Equiv.Perm (Fin k)} {i j : Fin n}
    {p : Fin k} (hb : Balanced x) (ne : i ≠ j)
    (h : Match x (Function.update y p j) σ) :
    ∃ q, p ≠ q ∧ y q = i ∧ col x q = col x p := by
  obtain ⟨q,hq,e⟩ := match_surjective h hb p i
  have np : q ≠ p := by
    intro eq
    subst q
    rw [Function.update_self] at hq
    exact ne hq.symm
  rw [Function.update_of_ne np] at hq
  exact ⟨q,Ne.symm np,hq,e⟩

theorem match_swap {x y : Word k n} {σ : Equiv.Perm (Fin k)}
    {p q : Fin k} {j : Fin n} (h : Match x (Function.update y p j) σ)
    (ne : p ≠ q) (hc : col x q = col x p) (e : y q = y p) :
    Match x (Function.update y q j) (σ * Equiv.swap p q) := by
  intro r
  rw [Equiv.Perm.mul_apply]
  by_cases ep : r = p
  · subst r
    rw [Equiv.swap_apply_left, Function.update_of_ne ne]
    obtain ⟨h1,h2⟩ := h q
    rw [Function.update_of_ne (Ne.symm ne)] at h2
    exact ⟨h1.trans hc,h2.trans e⟩
  by_cases eq : r = q
  · subst r
    rw [Equiv.swap_apply_right, Function.update_self]
    obtain ⟨h1,h2⟩ := h p
    rw [Function.update_self] at h2
    exact ⟨h1.trans hc.symm,h2⟩
  · simp only [Equiv.swap_apply_def, ite_eq_right ep, ite_eq_right eq,
      Function.update_of_ne eq]
    obtain ⟨h1,h2⟩ := h r
    rw [Function.update_of_ne ep] at h2
    exact ⟨h1,h2⟩

theorem block_cancellation {x y : Word k n} {σ : Equiv.Perm (Fin k)}
    {p q : Fin k} {j : Fin n} (h : Match x (Function.update y p j) σ)
    (ne : p ≠ q) (hc : col x q = col x p) (e : y q = y p) :
    (block x (Function.update y q j) : R) = -block x (Function.update y p j) := by
  rw [block_of_match (match_swap h ne hc e),block_of_match h]
  simp [Equiv.Perm.sign_swap ne]

theorem block_killed {x : Word k n} (b : Balanced x) :
    KilledAll (block x : Coeff k n R) := by
  intro i j ne y
  rw [move_eval]
  by_cases hz : ∀ p ∈ occ y i, (block x (Function.update y p j) : R) = 0
  · exact sum_eq_zero hz
  push Not at hz
  obtain ⟨p,hp,nh⟩ := hz
  obtain ⟨σ,h⟩ := match_of_ne nh
  obtain ⟨q,np,hq,hc⟩ := pair_partner b ne h
  have sub : ({p,q} : Finset (Fin k)) ⊆ occ y i := by
    simp [insert_subset_iff,hq, mem_occ.mp hp]
  rw [←sum_subset sub]
  · rw [sum_pair np, block_cancellation h np hc (hq.trans (mem_occ.mp hp).symm),add_neg_cancel]
  · intro a _ ha
    have ap : a ≠ p := fun e => ha (by simp [e])
    have aq : a ≠ q := fun e => ha (by simp [e])
    by_contra nz
    obtain ⟨τ,ht⟩ := match_of_ne nz
    apply np
    apply match_injective ht hc.symm
    rw [Function.update_of_ne (Ne.symm ap), Function.update_of_ne (Ne.symm aq),
        hq, mem_occ.mp hp]

end
end NormTensor
