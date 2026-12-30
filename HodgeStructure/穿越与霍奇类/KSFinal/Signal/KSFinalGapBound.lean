import KSFinalSExact
import KSFinalLContrast

namespace KSFinal
noncomputable section
namespace Gap
open Forms


variable {X : Type} [AddCommGroup X] [Module ℚ X] (G : Energy ℚ X)

/-- A self-adjoint operator with spectrum in {0, 16, -16}, proved
    directly from its cubic identity over the rationals. -/
theorem upper (S : Module.End ℚ X) (hs : ∀ x y, G.B (S x) y=G.B x (S y))
    (hc : ∀ x, S (S (S x))=(256:ℚ) • S x) (x : X) :
    G.B x (S x) ≤ 16 * G.sq x := by
  have he : G.sq (S (S x)) = 256*G.sq (S x) := by
    unfold Energy.sq
    rw [hs,hc,map_smul,smul_eq_mul]
  have ha := G.nonneg (S (S x)-(256:ℚ) • x)
  rw [G.sq_sub,he,G.sq_smul,map_smul,smul_eq_mul,hs (S x) x] at ha
  have hb := G.nonneg (S x-(16:ℚ) • x)
  rw [G.sq_sub,G.sq_smul,map_smul,smul_eq_mul,G.symm (S x) x] at hb
  unfold Energy.sq at *
  linarith

/-- A linear map into the smaller subspace must be injective if its
    kernel would force the prescribed average above a quadratic bound. -/
theorem forced [FiniteDimensional ℚ X] (A B : Submodule ℚ X) (h : B≤A)
    (S L : Module.End ℚ X)
    (hl : ∀ x∈A, L x∈B) (r c : ℚ) (hr : r<c)
    (hb : ∀ x, G.B x (S x) ≤ r*G.sq x)
    (hc : ∀ x∈A, L x=0 → G.B x (S x)=c*G.sq x) : A=B := by
  let f := (L.domRestrict A).codRestrict B (fun x => hl x x.property)
  have hi : Function.Injective f := by
    intro x y he
    have hv : L (x.val-y.val)=0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val he
    have ht := hb (x.val-y.val)
    rw [hc _ (A.sub_mem x.property y.property) hv] at ht
    apply Subtype.ext
    by_contra hne
    have hp : 0<G.sq (x.val-y.val) := G.pos _ (sub_ne_zero.mpr hne)
    exact (mul_lt_mul_of_pos_right hr hp).not_ge ht
  exact (Submodule.eq_of_le_of_finrank_le h
    (LinearMap.finrank_le_finrank_of_injective hi)).symm

end Gap
end
end KSFinal
