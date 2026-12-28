module

public import LogRank.SpreadExpense

/-! Conditional images and products of two independent laws. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


def post (p : Law A) (F : A → B) (J : A → C) (b : B) := law (fiber p F b) J

theorem post_mix (p : Law A) (F : A → B) (J : A → C) :
    mix (law p F) (post p F J) = law p J := by
  unfold post
  rw [← law_mix,reassemble]

theorem post_entropy (p : Law A) (F : A → B) (J : A → C) :
    E (law p F) (fun b => H (post p F J b)) = given p J F :=
  conditional _ _ _

theorem pair_fiber (p : Law A) (q : Law B) (F : A → C) (J : B → D)
    {z : C × D} (hz : 0 < (pair (law p F) (law q J)).val z) :
    fiber (pair p q) (fun x => (F x.1,J x.2)) z =
      pair (fiber p F z.1) (fiber q J z.2) := by
  apply Subtype.ext
  funext x
  apply mul_left_cancel₀ hz.ne'
  have he := fiber_mul (pair p q) (fun x => (F x.1,J x.2)) z x
  rw [law_pair] at he
  rw [he]
  change _ = (law p F).val z.1 * (law q J).val z.2 *
    ((fiber p F z.1).val x.1 * (fiber q J z.2).val x.2)
  rw [mul_mul_mul_comm,fiber_mul,fiber_mul]
  rcases z with ⟨c,d⟩
  by_cases h : F x.1 = c <;> by_cases k : J x.2 = d <;> simp [pair,draw,h,k]

variable [AddCommGroup G]

theorem cond_plus (p : Law A) (q : Law B) (F : A → C) (J : B → D)
    (u : A → G) (v : B → G) :
    E (pair (law p F) (law q J)) (fun z =>
      H (plus (post p F u z.1) (post q J v z.2))) =
      given (pair p q) (fun x => u x.1 + v x.2) (fun x => (F x.1,J x.2)) := by
  rw [← conditional,law_pair]
  apply E_eq
  intro z hz
  rw [pair_fiber p q F J hz,info,plus_laws]
  rfl

theorem cond_R (p : Law A) (q : Law B) (F : A → C) (J : B → D)
    (u : A → G) (v : B → G) :
    E (pair (law p F) (law q J)) (fun z =>
      R (post p F u z.1) (post q J v z.2)) =
      2 * given (pair p q) (fun x => u x.1 + v x.2) (fun x => (F x.1,J x.2)) -
        given p u F - given q v J := by
  unfold R
  rw [E_sub,E_sub,E_mul,cond_plus p q F J u v]
  simp only [E_pair,E_const,post_entropy]

end LogRank.Spread
