import KSFullRealignKernel

namespace KSRealign
open Filter Topology KSRegular KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSPlane (Δ shift)
open KSLevel (Weight)
open KSTurning (Twist)
open KSDown (Stage)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}
    {F : Transport M} {G : Transport N} {d i : ℤ}
    {u : V → M →+ N}

open KSNative (ModelAt)
variable (L : Twist) {r : V → M →ₗ[ℂ] N} {H : Set V}

theorem transformed (a : stable S) (h : ModelAt S A i F r H G) :
    ModelAt S A i (twist L F) (r ∘ L.axis.f) (L.axis.f ⁻¹' H) (twist L G) := by
  refine ⟨fun z => h.zero (L.axis.f z),?_,?_,?_⟩
  · intro d z x
    rw [Function.comp_apply,Function.comp_apply,L.deck,value,value,map_smul,h.compatible]
  · intro p x t
    obtain ⟨f,g,v⟩ := h.read _ _ (unroll L.axis a t)
    refine ⟨f ∘ L.axis.f,?_,?_⟩
    · filter_upwards [back L.axis g] with z b
      exact FiniteAt.pre L.axis.forward b
    filter_upwards [back L.axis v] with z b t'
    simpa only [Function.comp_apply,L.axis.gf] using b t'
  intro p v t
  have e : ∀ᶠ z in 𝓝 (L.axis.f p), FiniteAt z (v ∘ L.axis.g) := by
    filter_upwards [near L.axis t] with z b
    exact FiniteAt.pre L.axis.reverse b
  obtain ⟨f,g,w⟩ := h.lift _ _ e
  refine ⟨f ∘ L.axis.f,germ a L.axis.forward g,?_⟩
  filter_upwards [back L.axis w] with z b t'
  simpa only [Function.comp_apply,L.axis.gf] using b t'

end
end KSRealign