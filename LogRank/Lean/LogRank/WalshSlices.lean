module

public import LogRank.DyadicRank

/-! Splitting a subset of the cube by union and intersection.
We track the sums themselves, before taking absolute values. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

def cons (b : Bool) (x : Bits n) : Bits (n+1) := Fin.cons b x

def join (f : Bits (n+1) → Bool) (x : Bits n) : Bool :=
  f (cons false x) || f (cons true x)

def meet (f : Bits (n+1) → Bool) (x : Bits n) : Bool :=
  f (cons false x) && f (cons true x)

def first (f : Bits (n+1) → Bool) (x : Bits n) : Bool := ! f (cons false x)

def total (h : Bits n → Bool) (g : Bits n → ℝ) :=
  ∑ x, values h x * g x

def weight (h : Bits n → Bool) := total h fun _ => 1
def letter (b : Bool) : ℝ := if b then -1 else 1
def moment (h : Bits n → Bool) (i : Fin n) := total h fun x => letter (x i)
def bias (h : Bits n → Bool) := ∑ i, |moment h i|

theorem cons_char (b e : Bool) (x y : Bits n) :
    character (cons b x) (cons e y) = phase b e * character x y := by
  rw [character,Fin.prod_univ_succ]
  simp [cons,character]

theorem total_add (f : Bits (n+1) → Bool) (g : Bits (n+1) → ℝ) :
    total f g =
      total (join f) (fun x => g (cons (first f x) x)) +
      total (meet f) (fun x => g (cons true x)) := by
  let e : Bool × Bits n ≃ Bits (n+1) := Fin.consEquiv (fun _ => Bool)
  unfold total
  rw [← e.sum_comp (fun x => values f x * g x),Fintype.sum_prod_type,Fintype.sum_bool,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  change values f (cons true x) * g (cons true x) +
    values f (cons false x) * g (cons false x) = _
  cases ha : f (cons false x) <;> cases hb : f (cons true x) <;>
    simp [values,first,join,meet,ha,hb,add_comm]

theorem head_le (f : Bits (n+1) → Bool) :
    |moment f 0| ≤ weight (join f) - weight (meet f) := by
  rw [moment,total_add,weight,weight,total,total,total,total,← sum_add_distrib,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have he (b : Bool) : cons b x 0 = b := rfl
  simp only [he]
  cases ha : f (cons false x) <;> cases hb : f (cons true x) <;>
    norm_num [values,first,join,meet,letter,ha,hb]

theorem tail_eq (f : Bits (n+1) → Bool) (i : Fin n) :
    moment f i.succ = moment (join f) i + moment (meet f) i := by
  rw [moment,total_add]
  simp [cons,moment]

theorem bias_split (f : Bits (n+1) → Bool) :
    bias f ≤ (weight (join f) - weight (meet f)) + (bias (join f) + bias (meet f)) := by
  rw [bias,Fin.sum_univ_succ,bias,bias,← sum_add_distrib]
  refine add_le_add (head_le f) (sum_le_sum fun i _ => ?_)
  rw [tail_eq]
  exact abs_add_le _ _

end LogRank.Walsh
