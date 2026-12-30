module

public import LogRank.DyadDiagonal

/-! Uniform coefficients index an additive family of observations on
the same finite probability space. The first and second conditional
averages always refer to fresh coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dyad

open Finset Real Spread
open scoped Classical

variable {A B C D G I : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype G] [Fintype I]

variable [AddCommGroup I]

def coins (I : Type) [Fintype I] [AddCommGroup I] : Law I :=
  uniformOn univ univ_nonempty

theorem coins_pos (i : I) : 0 < (coins I).val i :=
  by rw [coins,uniform_mem univ_nonempty (mem_univ i),card_univ]; positivity

theorem shift (f : I → ℝ) (i : I) :
    E (coins I) (fun j => f (i+j)) = E (coins I) f := by
  have hh : ∑ j, f (i+j) = ∑ j, f j := Equiv.sum_comp (Equiv.addLeft i) f
  simp only [coins,uniformOn,E,mem_univ,ite_true,← Finset.mul_sum,hh]

def average (p : Law A) (F : I → A → G) :=
  E (coins I) fun i => info p (F i)

def after (p : Law A) (F : I → A → G) (X : A → B) :=
  E (coins I) fun i => given p (F i) X

def first (p : Law A) (F : I → A → G) :=
  E (coins I) fun i => after p F (F i)

def second (p : Law A) (F : I → A → G) :=
  E (coins I) fun i => E (coins I) fun j => after p F (fun a => (F i a,F j a))

theorem average_nonneg (p : Law A) (F : I → A → G) : 0 ≤ average p F := by
  rw [average,← E_const (coins I) 0]
  exact E_le fun _ _ => info_nonneg _ _

theorem first_le (p : Law A) (F : I → A → G) : first p F ≤ average p F := by
  rw [first,← E_const (coins I) (average p F)]
  exact E_le fun _ _ => E_le fun _ _ => given_le _ _ _

theorem average_fiber (p : Law A) (F : I → A → G) (X : A → B) :
    E (law p X) (fun x => average (fiber p X x) F) = after p F X := by
  rw [after]
  simp only [average]
  rw [E_swap]
  exact E_eq fun _ _ => conditional _ _ _

theorem after_fiber (p : Law A) (F : I → A → G) (X : A → B) (Y : A → C) :
    E (law p X) (fun x => after (fiber p X x) F Y) =
      after p F (fun a => (X a,Y a)) := by
  simp only [after]
  rw [E_swap]
  exact E_eq fun _ _ => given_twice _ _ _ _

theorem first_fiber (p : Law A) (F : I → A → G) (X : A → B) :
    E (law p X) (fun x => first (fiber p X x) F) =
      E (coins I) (fun i => after p F (fun a => (X a,F i a))) := by
  simp only [first]
  rw [E_swap]
  exact E_eq fun _ _ => after_fiber _ _ _ _

end LogRank.Dyad
