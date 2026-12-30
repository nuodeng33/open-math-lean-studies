import KSFinalDyAlphabet

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


open Letter

abbrev Word := Multiset Letter

def atom (x : Letter) : Word := {x}

def pair (x : Letter) := atom x + atom (opposite x)

def split (b : Bool) (e j : ℕ) :=
  atom (node b (e+1) j) + atom (node b (e+1) (j+2^e)) + atom half

def cell (b : Bool) (e j : ℕ) := split b e j + atom (node (!b) e j)

def val (a : ℕ) (S : Word) := (S.map (mark a)).sum

theorem val_add (a : ℕ) (S T : Word) : val a (S+T)=val a S+val a T := by simp [val]

theorem val_atom (a : ℕ) (x : Letter) : val a (atom x)=mark a x := by simp [val,atom]

theorem val_pair (a : ℕ) (x : Letter) : val a (pair x)=0 := by
  rw [pair,val_add,val_atom,val_atom,opp_mark,add_neg_cancel]

theorem val_split (b : Bool) {a e : ℕ} (h : e<a) (j : ℕ) :
    val a (split b e j)=mark a (node b e j) := by
  simp only [split,val_add,val_atom,mark,chargeP,chargeB]
  apply Prod.ext
  · simp only [Prod.fst_add,add_zero,norm_split h,pow_add]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> ring
  simp only [Prod.snd_add,ite_eq_right h.ne]
  by_cases h' : e+1=a <;> simp [h',two_zero]

theorem val_cell (b : Bool) {a e : ℕ} (h : e<a) (j : ℕ) :
    val a (cell b e j)=0 := by
  rw [cell,val_add,val_split b h j,val_atom]
  change mark a (node b e j) + mark a (opposite (node b e j)) = 0
  rw [opp_mark,add_neg_cancel]

/-- Positive assembly of pairs and four-letter blocks. The only
    authorized cancellation deletes a full pair of opposite letters. -/
inductive Makes (a : ℕ) : Word → Prop
  | nil : Makes a 0
  | duo (x : Letter) : Makes a (pair x)
  | four (b : Bool) {e : ℕ} (h : e<a) (j : ℕ) (hj : j<2^e) : Makes a (cell b e j)
  | add {S T : Word} : Makes a S → Makes a T → Makes a (S+T)
  | cancel {S : Word} (x : Letter) : Makes a (S+pair x) → Makes a S

theorem makes_zero {a : ℕ} {S : Word} (h : Makes a S) : val a S=0 := by
  induction h with
  | nil => simp [val]
  | duo x => exact val_pair a x
  | four b he j _ => exact val_cell b he j
  | add _ _ h1 h2 => rw [val_add,h1,h2,zero_add]
  | cancel x _ ih => rwa [val_add,val_pair,add_zero] at ih

theorem pull {a e : ℕ} (he : e<a) (b : Bool) (j : ℕ) (hj : j<2^e)
    (T : Word) (h : Makes a (T+split b e j)) :
    Makes a (T+atom (node b e j)) := by
  apply Makes.cancel half
  apply Makes.cancel (node b (e+1) j)
  apply Makes.cancel (node b (e+1) (j+2^e))
  have he' := Makes.add h (.four (!b) he j hj)
  have hw :
      T+split b e j+cell (!b) e j =
      T+atom (node b e j)+pair half+pair (node b (e+1) j)+pair (node b (e+1) (j+2^e)) := by
    simp only [split,cell,pair,opposite,Bool.not_not]
    ac_rfl
  rw [← hw]
  exact he'

end Fermat

end Dyadic
end
end KSFinal
