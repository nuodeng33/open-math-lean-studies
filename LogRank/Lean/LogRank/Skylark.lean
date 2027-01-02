module

public import LogRank.SkylarkFamily

/-! Choose the matrix after the observations. Neither its column count nor the inverse cost of its ambient prefix enters the price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


open Jade (Input Target Active)

def Bound (f : Coef Z d) (L ξ : ℝ) (H : Op Z d) : Prop :=
  ∀ s, 1 ≤ s → s ≤ d →
    L^(2*s) * en (read (down Z d * H) f s) ≤
      160^s * (64*amplitude d (Angle.mass H)) * Jade.scale d ξ

theorem after (hf : Input m k L η ξ f P)
    (hu : central u) {ε : ℝ} (hp : Cost (hankel u - P*hankel u) (ε^2))
    (hj : j ≤ N) (hr : Active d j ε η)
    (hh : Contractive H) (he : Arc.G u N j * H = H) :
    Bound f L ξ H := by
  obtain ⟨C,hC,hc⟩ := Arc.G_origin u hj
  rw [Brook.amp_pow] at hc
  have hs := Jade.suits hu hp hC (Arc.G_short u N j) hc hr
  have he' : kernel u * (C * H) = H := by rw [← Matrix.mul_assoc,hC,he]
  intro s h₀ hd
  apply family hf he' hh _ h₀ hd
  intro x hx
  obtain ⟨ht,_,hz⟩ := hs _ hx
  have he₁ : Arc.G u N j *ᵥ H *ᵥ x = H *ᵥ x := by rw [mulVec_mulVec,he]
  rw [he₁] at ht hz
  exact ⟨ht,hz⟩

theorem subspace (hf : Input m k L η ξ f P)
    {ε : ℝ} (hu : Target P ε u) (hj : j ≤ N) (hr : Active d j ε η) :
    ∀ H : Op Z d, Contractive H → Arc.G u N j * H = H → Bound f L ξ H :=
  fun _ => after hf hu.symm hu.close hj hr

end LogRank.Skylark
