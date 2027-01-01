import PgCut

namespace Crown
open Equiv Equiv.Perm

variable {A B : Type} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]

theorem inside {G : Subgroup (Perm (A × B))} {W : Finset A}
    (hG : parcel G W) (bound : 2 * max 5 (Fintype.card B + 1) ≤ W.card + 1)
    (x : W) :
    ∃ f : W → Perm B, f x = 1 ∧
      (∀ s ∈ alternatingGroup W, ∃ g ∈ G, Rest g Wᶜ ∧
        ∀ (a : W) (z : B), g (a.val,z) = ((s a).val, f (s a) ((f a)⁻¹ z))) ∧
      ∀ a : W, x ≠ a → ∃ g ∈ G, Rest g Wᶜ ∧ ∀ z, g (x.val,z) = (a.val,f a z) := by
  have hf := cut_full hG (by omega) (by omega)
  obtain ⟨f,fx,h,v⟩ := pure hf (by rwa [Fintype.card_coe]) x
  refine ⟨f,fx,?_,?_⟩
  · intro s hs
    obtain ⟨g,hg,r,p⟩ := h s hs
    exact ⟨g,hg,r,fun a z => p (a,z)⟩
  · intro a ha
    obtain ⟨s,⟨g,hg,r,p⟩,u⟩ := v a ha
    refine ⟨g,hg,r,?_⟩
    intro z
    rw [p (x,z),u]

end Crown
