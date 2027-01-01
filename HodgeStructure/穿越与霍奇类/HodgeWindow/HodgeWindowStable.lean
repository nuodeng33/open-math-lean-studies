import HodgeWindowIterate

namespace HodgeWindow

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {I : Type*}

variable (D : Operators K V I) (F : Submodule K V)

open Module
variable [FiniteDimensional K V]

theorem retain (j : ℕ) : fixed D F ≤ chain D F j :=
  fun x hx => (words D F j x).mpr (fun is _ => all_words D F hx is)

omit [FiniteDimensional K V] in
theorem maximal {U : Submodule K V} (h : U ≤ F)
    (stable : ∀ i : I, ∀ x ∈ U, D.pull i x ∈ U) : U ≤ fixed D F := by
  have aux : ∀ j : ℕ, U ≤ chain D F j := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih =>
      exact fun x hx => (keep D F j).mpr ⟨ih hx, fun i => ih (stable i x hx)⟩
  exact aux _

noncomputable def loss : ℕ := finrank K F - finrank K (fixed D F)

theorem sharp_stop (j : ℕ) (h : loss D F ≤ j) : chain D F j = fixed D F := by
  have hx : chain D F (j+1) = chain D F j := by
    by_contra hn
    have ha := pay_drop D F j hn
    have hb := Submodule.finrank_mono (retain D F (j+1))
    unfold loss at h
    omega
  apply le_antisymm _ (retain D F j)
  apply maximal D F (substart D F j)
  intro i x hmem
  have hy : x ∈ chain D F (j+1) := hx.symm ▸ hmem
  exact ((keep D F j).mp hy).2 i

theorem optimal_test (x : V) :
    x ∈ fixed D F ↔ ∀ is : List I, is.length ≤ loss D F → transport D is x ∈ F := by
  exact (show x ∈ fixed D F ↔ x ∈ chain D F (loss D F) by
    rw [sharp_stop D F _ le_rfl]).trans (words D F _ _)

end HodgeWindow
