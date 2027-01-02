import NoLossSupport

noncomputable section
namespace NoLoss
open Polynomial

variable {R B : Type*} [CommRing R] [CommRing B]

theorem substitute (q : R[X] →+* B) (u : R) (hu : q X = q (C u)) (P : R[X]) :
    q P = q (C (P.eval u)) := by
  induction P using Polynomial.induction_on' with
  | add p t hp ht =>
    rw [map_add, hp, ht, eval_add, map_add, map_add]
  | monomial i r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hu, eval_mul, eval_C, eval_pow, eval_X,
      map_mul, map_pow, map_mul, map_pow]

variable {d D a : ℕ} {h : R} (w : Chern D a (X + C h)) (q : Rows R →+* B)

/-- Data supplied by the projection, high-support and jet geometry in 635–640. -/
structure Input (d : ℕ) {D a : ℕ} (h : R) (w : Chern D a (X + C h))
    (q : Rows R →+* B) : Prop where
  dimension : h^(d+1) = 0
  positive : 0 < D
  onto : Function.Surjective q
  support : ∀ P, q P = 0 → Lost d h w P
  axis : q X = 0
  own : q (C (w.v 1)) = 0
  mark : q (C (((D*a+1 : ℕ) : R[X]) * (X + C h))) = 0

def pull (q : Rows R →+* B) : R →+* B := (q.comp C).comp C

theorem reduce (i : Input d h w q) (P : Rows R) :
    q P = pull q (read h P) := by
  let t : R[X] →+* B := q.comp C
  have e : t (X + C h) = 0 := w.adjacent t i.positive i.own i.mark
  have key : t X = t (C (-h)) := by
    rw [map_add] at e
    rw [map_neg, map_neg]
    exact eq_neg_of_add_eq_zero_left e
  exact (substitute q (0 : R[X]) (by rw [map_zero, map_zero, i.axis]) P).trans
    (substitute t (-h) key _)

theorem same (i : Input d h w q) (P Q : Rows R) :
    q P = q Q ↔ read h P = read h Q := by
  constructor
  · intro e
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact zero_of_lost i.dimension (i.support (P - Q) (by rw [map_sub,e,sub_self]))
  · intro e
    rw [reduce w q i P, reduce w q i Q, e]

theorem total (i : Input d h w q) : Function.Bijective (pull q) := by
  constructor
  · intro x y e
    have r := (same w q i (C (C x)) (C (C y))).mp e
    simpa [read] using r
  · intro b
    obtain ⟨P,rfl⟩ := i.onto b
    exact ⟨_,(reduce w q i P).symm⟩

def iso (i : Input d h w q) : R ≃+* B := RingEquiv.ofBijective (pull q) (total w q i)

theorem recover_image (i : Input d h w q) (P : Rows R) :
    (iso w q i).symm (q P) = read h P := by
  apply (iso w q i).injective
  rw [RingEquiv.apply_symm_apply]
  exact reduce w q i P

end NoLoss
