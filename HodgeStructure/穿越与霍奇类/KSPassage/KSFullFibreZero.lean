import KSFullFibreRestriction

namespace KSFibre
open Filter Topology KSRegular KSSections
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Hom Weight)
open scoped Classical
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

variable {U W Y : Open} {S : Model M} {T : Model N}
  {A : Weight M} {B : Weight N} {i j : ℤ}

variable {p : V} {u v : V → M}

theorem preserves {u : V → M} (h : FiniteAt p u) (m : ∀ z, u z ∈ A i) (e : u p=0)
    (S : Model M) (T : Model N) (B : Weight N) (j : ℤ) :
    ∃ U : Open, p ∈ U ∧ ∀ W : Open, W ≤ U → ∀ w : p ∈ W,
      ∀ x : degree W S A i, (∀ z, x.val z=u z.val) →
        ∀ F : degree W S A i →ₗ[ring W] degree W T B j, (F x).val ⟨p,w⟩=0 := by
  let r := (A i).subtype.leftInverse
  have g (z : V) : r (u z)=⟨u z,m z⟩ :=
    LinearMap.leftInverse_apply_of_inj (A i).ker_subtype (⟨u z,m z⟩ : A i)
  obtain ⟨U,a,d⟩ := moduleRule r S T B j h
  refine ⟨U,a,?_⟩
  intro W b w x q F
  obtain ⟨y,t,s⟩ := d W b w
  have c : x=y := by
    apply Subtype.ext
    funext z
    rw [q,t,g]
  rw [c,s]
  change (F (const W S A i (r (u p)))).val ⟨p,w⟩=0
  rw [e,map_zero,show const W S A i 0 = 0 from rfl,map_zero]
  rfl

end
end KSFibre