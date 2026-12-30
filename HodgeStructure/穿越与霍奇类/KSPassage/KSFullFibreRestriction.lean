import KSFullFibreReadout

namespace KSFibre
open Filter Topology KSRegular KSSections
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Hom Weight)
open scoped Classical
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

variable {U W Y : Open}
  {A : Weight M} {i : ℤ}

variable {p : V} {u v : V → M}

variable (r : M →ₗ[ℂ] A i) (S : Model M) (T : Model N) (B : Weight N) (j : ℤ)

theorem moduleRule (h : FiniteAt p u) :
    ∃ U : Open, p ∈ U ∧ ∀ W : Open, W ≤ U → ∀ w : p ∈ W, test r S T B j u ⟨p,w⟩ := by
  induction h with
  | constant x =>
    exact ⟨⊤,by simp,fun W _ _ => ⟨const W S A i (r x),fun _ => rfl,fun _ => rfl⟩⟩
  | add _ _ a b =>
    obtain ⟨U,k,m⟩ := a
    obtain ⟨Y,q,l⟩ := b
    exact ⟨U⊓Y,⟨k,q⟩,fun W e w => add r S T B j _
      (m W (e.trans inf_le_left) w) (l W (e.trans inf_le_right) w)⟩
  | scale h _ b =>
    obtain ⟨U,k,m⟩ := shrink h
    obtain ⟨Y,q,l⟩ := b
    exact ⟨U⊓Y,⟨k,q⟩,fun W e w => scale r S T B j _ _
      (fun z d => m z (e d).1) (l W (e.trans inf_le_right) w)⟩
  | equal _ h b =>
    obtain ⟨U,k,m⟩ := shrink h
    obtain ⟨Y,q,l⟩ := b
    refine ⟨U⊓Y,⟨k,q⟩,?_⟩
    intro W e w
    obtain ⟨x,t,s⟩ := l W (e.trans inf_le_right) w
    refine ⟨x,?_,?_⟩
    · intro y
      rw [←m y.val (e y.property).1]
      exact t y
    intro F
    rw [←m _ (e w).1]
    exact s F

end
end KSFibre