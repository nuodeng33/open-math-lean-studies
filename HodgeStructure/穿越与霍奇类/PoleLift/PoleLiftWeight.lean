import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

namespace PoleLift

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- In the application, a and u are ordinary differentials, b and v are
wedges with the differential of F. Only the displayed three terms are used. -/
structure Window (A B C : Type*) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] where
  a : A →+ B
  b : A →+ B
  u : B →+ C
  v : B →+ C
  ua : ∀ x, u (a x) = 0
  vb : ∀ x, v (b x) = 0
  mix : ∀ x, u (b x) + v (a x) = 0
  lower : ∀ y, v y = 0 → ∃ x, b x = y

variable (T : Window A B C)

/-- z is the piece of weight -d, y i the piece of weight i*d. -/
def Tail (t : C) :=
  ∃ (z : B) (y : ℕ → B) (N : ℕ), y N = 0 ∧
  (∀ i < N, T.u (y (i+1)) + T.v (y i) = 0) ∧ T.u (y 0) + T.v z = t

theorem lower_step {p q : B} (k : T.u p + T.v q = 0)
    (x : A) (hx : T.b x = p) : ∃ w, T.b w = q - T.a x := by
  apply T.lower
  rw [map_sub,sub_eq_zero]
  apply add_left_cancel (a:=T.u p)
  rw [k,←hx,T.mix]

theorem drop (N : ℕ) (y : ℕ → B) (hn : y N = 0)
    (eq : ∀ i < N, T.u (y (i+1)) + T.v (y i) = 0) :
    ∃ x, T.u (T.b x) = T.u (y 0) := by
  induction N generalizing y with
  | zero => exact ⟨0,by rw [hn,map_zero]⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih (fun i => y (i+1)) hn
      (fun i hi => eq (i+1) (Nat.succ_lt_succ hi))
    have h : T.u (T.b x) + T.v (y 0) = 0 := by
      rw [hx]
      exact eq 0 (Nat.zero_lt_succ _)
    obtain ⟨w,hw⟩ := lower_step T h x rfl
    exact ⟨w,by rw [hw,map_sub,T.ua,sub_zero]⟩

theorem tail_iff (t : C) : Tail T t ↔ ∃ z, T.v z = t := by
  constructor
  · rintro ⟨z,y,n,h,e,rfl⟩
    obtain ⟨x,hx⟩ := drop T n y h e
    have hm : T.u (T.b x) = -T.v (T.a x) := eq_neg_of_add_eq_zero_left (T.mix x)
    refine ⟨z-T.a x,?_⟩
    rw [← hx,hm,map_sub]
    abel
  · rintro ⟨z,rfl⟩
    exact ⟨z,fun _ => 0,0,rfl,fun _ i => (Nat.not_lt_zero _ i).elim,by rw [map_zero,zero_add]⟩

end PoleLift
