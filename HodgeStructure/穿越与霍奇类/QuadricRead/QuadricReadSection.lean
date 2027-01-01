import QuadricReadIntegral
import Mathlib.Tactic.NormNum

noncomputable section

namespace QuadricRead

variable {G H B : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]
    (C : Reflected G H B)
    {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]

def quarter (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] : V →+ V :=
  ((4 : k)⁻¹ • (LinearMap.id : V →ₗ[k] V)).toAddMonoidHom

theorem quarter_quadruple (x : V) :
    (quarter k V x + quarter k V x) + (quarter k V x + quarter k V x) = x := by
  let y := quarter k V x
  change (y+y)+(y+y) = x
  have h : (4 : k) = 1+1+1+1 := by norm_num
  calc
    _ = (4 : k) • y := by rw [h,add_smul,add_smul,add_smul,one_smul,add_assoc (y+y)]
    _ = x := smul_inv_smul₀ (by norm_num : (4 : k) ≠ 0) x

def intoIntegral (k : Type*) [Field k] [Module k V] (e : V →+ H) : V →+ G :=
  (doubleDiff C).comp (e.comp (quarter k V))

theorem into_character (e : V →+ H) (he : ∀ x, C.u (e x) = -e x) (x : V) :
    C.ch (intoIntegral C k e x) = e x := by
  change C.ch (doubleDiff C (e (quarter k V x))) = e x
  rw [double_formula,he,sub_neg_eq_add,map_add,he,← neg_add,sub_neg_eq_add,
    ← map_add,← map_add,quarter_quadruple]

omit [CharZero k]

theorem into_sign (e : V →+ H) (x : V) :
    C.s (intoIntegral C k e x) = -intoIntegral C k e x :=
  negative C _

theorem into_zero (e : V →+ H) {J : Type*} [AddCommGroup J] (f : G →+ J)
    (hs : ∀ y, f (C.s y) = f y) (x : V) :
    f (intoIntegral C k e x) = 0 := diff_reduced C f hs _

theorem into_natural {G' H' B' : Type*}
    [AddCommGroup G'] [AddCommGroup H'] [AddCommGroup B']
    (C' : Reflected G' H' B') (f : G →+ G') (g : H →+ H')
    (hs : ∀ y, f (C.s y) = C'.s (f y)) (hu : ∀ y, g (C.u y) = C'.u (g y))
    (hc : ∀ y, C'.ch (f y) = g (C.ch y)) (e : V →+ H) (e' : V →+ H')
    (he : ∀ x, g (e x) = e' x) (x : V) :
    f (intoIntegral C k e x) = intoIntegral C' k e' x := by
  change f (doubleDiff C (e (quarter k V x))) = doubleDiff C' (e' (quarter k V x))
  rw [diff_natural C C' f g hs hu hc,he]

end QuadricRead
