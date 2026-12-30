module

public import LogRank.BracketShort

/-! Read a prescribed binary word on an ordered list of rows.
The empty word and repeated probes are included in the count. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


def fiber (f : X → Y → Bool) (A : Finset Y) (l : Fin t → X) (w : Fin t → Bool) :=
  A.filter fun y => ∀ i, f (l i) y = w i

theorem fiber_cons (A : Finset Y) (x : X) (l : Fin t → X) (w : Fin (t+1) → Bool) :
    fiber f A (Fin.cons x l) w =
      fiber f (children (f x) (w 0) A) l (Fin.tail w) := by
  ext y
  rw [fiber,fiber,children,mem_filter,mem_filter,mem_filter]
  simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,Fin.tail,and_assoc]

variable [Fintype X] [Fintype Y]

def fails (f : X → Y → Bool) (A : Finset Y) (w : Fin t → Bool) (s : ℕ) :=
  univ.filter fun l => s * (fiber f A l w).card < Fintype.card Y

theorem expand (A : Finset Y) (w : Fin (t+1) → Bool) (s : ℕ) :
    (fails f A w s).card = ∑ i, (fails f (children (f i) (w 0) A) (Fin.tail w) s).card := by
  let F (z : Fin (t+1) → X) : ℕ :=
    if s * (fiber f A z w).card < Fintype.card Y then 1 else 0
  have he := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (t+1) => X)) F
  rw [Fintype.sum_prod_type] at he
  simpa only [F,Fin.consEquiv_apply,fiber_cons,← card_filter,fails] using he.symm

def bill (r s t : ℕ) := 2*s*rate r^t*t

theorem bill_next (r s t : ℕ) :
    2*s + bill r (s*rate r) t ≤ bill r s (t+1) := by
  have h : 1 ≤ rate r^(t+1) := Nat.one_le_pow _ _ (by unfold rate; omega)
  unfold bill
  calc
    _ ≤ 2*s*(rate r^(t+1)) + 2*(s*rate r)*rate r^t*t :=
      Nat.add_le_add (Nat.le_mul_of_pos_right _ h) le_rfl
    _ = _ := by rw [pow_succ]; ring

end LogRank.Bracket
