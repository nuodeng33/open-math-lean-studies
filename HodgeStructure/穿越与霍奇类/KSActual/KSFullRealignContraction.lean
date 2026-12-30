import KSFullRealignNative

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

open KSDeflate (Retract)
variable (L : Twist) (a : stable S) (b : stable T) (r : Retract S A X T B Y)

include a b in
def contract :
    Retract S A (X ∘ L.axis.f) T B (Y ∘ L.axis.f) where
  π := r.π
  ι := r.ι
  H := r.H
  forward := arrow L.axis a b r.forward
  backward := arrow L.axis b a r.backward
  homotopy := arrow L.axis a a r.homotopy
  split := r.split
  pro z := r.pro (L.axis.f z)
  sec z := r.sec (L.axis.f z)
  cone z := r.cone (L.axis.f z)

theorem projects (e : intertwines F G (fun _ => r.π)) :
    intertwines (twist L F) (twist L G) (fun _ => (contract L a b r).π) :=
  inter L e r.forward.regular.scales

variable {W : Type} [AddCommGroup W] [Module ℂ W] {R : Transport W} {v : V → N →ₗ[ℂ] W}
  {H : Set V} (k : Fin 6) (x : Stage S A X F) (s : KSBundle.Bundle R)

include b r in
theorem transfer (h : KSNative.ModelAt T B i G v H R)
    (c : KSResolve.ExactRead T B Y v i) (t : KSReduced.realized k x r G) :
    KSRealize.represents k (stage L a x) (L.axis.f ⁻¹' H) (bundle L s) i := by
  obtain ⟨e,_⟩ := t
  exact KSRealize.realize k _ (stage L b (r.stage e x)) _ (contract L a b r)
    (projects L a b r e) (transformed L b h) (exactRead L.axis b c)

end
end KSRealign