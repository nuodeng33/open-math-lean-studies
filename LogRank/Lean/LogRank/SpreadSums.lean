module

public import LogRank.SpreadShannon

/-! The doubled entropic Ruzsa distance on a finite binary group. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


variable [AddCommGroup G]

def Binary (G : Type) [AddCommGroup G] : Prop := ∀ a : G, a+a = 0

omit [Fintype G] in
theorem cancel2 (ht : Binary G) (x y : G) : x+(x+y) = y := by rw [← add_assoc,ht,zero_add]

omit [Fintype G] in
theorem cancel_cross (ht : Binary G) (x y z : G) : (x+y)+(x+z) = y+z := by
  rw [add_add_add_comm,ht,zero_add]

omit [Fintype G] in
theorem flip_eq (ht : Binary G) {x y z : G} : x+y = z ↔ x+z = y := by
  constructor <;> rintro rfl <;> rw [cancel2 ht]

def plus (p q : Law G) := law (pair p q) fun z => z.1 + z.2
def R (p q : Law G) := 2 * H (plus p q) - H p - H q

theorem E_plus (p q : Law G) (f : G → ℝ) :
    E (plus p q) f = E p (fun a => E q (fun b => f (a+b))) := by
  rw [plus,E_law,E_pair]

theorem plus_comm (p q : Law G) : plus p q = plus q p := by
  apply law_ext
  intro f
  rw [E_plus,E_plus,E_swap]
  simp_rw [add_comm]

theorem plus_assoc (p q r : Law G) : plus (plus p q) r = plus p (plus q r) := by
  apply law_ext
  intro f
  simp only [E_plus,add_assoc]

theorem R_comm (p q : Law G) : R p q = R q p := by
  rw [R,R,plus_comm]
  ring

theorem plus_mix (p : Law A) (q : A → Law G) (r : Law G) :
    plus (mix p q) r = mix p (fun a => plus (q a) r) := by
  apply law_ext
  intro f
  simp only [E_plus,E_mix]

theorem plus_eq (p q : Law G) : plus p q = mix p (fun a => law q (a + ·)) :=
  law_draw _ _ _

theorem H_plus_right (p q : Law G) : H q ≤ H (plus p q) := by
  have h := mix_ge p (fun a => law q (a + ·))
  simp only [H_inj _ (add_right_injective _),E_const,← plus_eq] at h
  exact h

theorem H_plus_left (p q : Law G) : H p ≤ H (plus p q) := by
  rw [plus_comm]; exact H_plus_right _ _

theorem R_nonneg (p q : Law G) : 0 ≤ R p q := by
  rw [R]
  linarith only [H_plus_left p q,H_plus_right p q]

end LogRank.Spread
