module

public import LogRank.JointAvoidScore
public import LogRank.JointSelectBasic

/-! Relative density of each initial letter and the ordinary average on its retained suffixes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
variable {s g ℓ : ℕ} {t ε : ℝ}

abbrev W (X : Type) (s : ℕ) := Fin s → X

def av (U : Finset X) (a : X → ℝ) := (∑ i ∈ U, a i)/(U.card:ℝ)

theorem av_nn {a : X → ℝ} (ha : ∀ x, 0 ≤ a x) (U : Finset X) : 0 ≤ av U a :=
  div_nonneg (sum_nonneg fun i _ => ha i) (by positivity)

variable [Fintype X] {U : Finset (W X (s+1))}

def tails (U : Finset (W X (s+1))) (i : X) :=
  univ.filter fun w : W X s => Fin.cons i w ∈ U

def wt (U : Finset (W X (s+1))) (i : X) : ℝ :=
  (Fintype.card X:ℝ) * (tails U i).card / U.card

def price (U : Finset (W X (s+1))) (a : W X (s+1) → ℝ) (i : X) :=
  av (tails U i) (fun x => a (Fin.cons i x))

def prop (U : Finset X) : ℝ := (U.card:ℝ) / Fintype.card X

theorem by_head (U : Finset (W X (s+1))) (a : W X (s+1) → ℝ) :
    (∑ i, ∑ w ∈ tails U i, a (Fin.cons i w)) = ∑ x ∈ U, a x := by
  let g := fun x => if x ∈ U then a x else 0
  have h := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (s+1) => X)) g
  rw [Fintype.sum_prod_type] at h
  change (∑ i, ∑ w : W X s, g (Fin.cons i w)) = ∑ x, g x at h
  unfold tails
  simpa only [g,← sum_filter,show (univ.filter fun x => x ∈ U) = U by ext; simp] using h

theorem by_card (U : Finset (W X (s+1))) :
    ∑ i, ((tails U i).card:ℝ) = U.card := by
  simpa using by_head U (fun _ => 1)

theorem wt_sum (hu : U.Nonempty) : ∑ i, wt U i = (Fintype.card X:ℝ) := by
  have hp : (U.card:ℝ) ≠ 0 := by exact_mod_cast hu.card_pos.ne'
  simp only [wt,← sum_div,← mul_sum,by_card,mul_div_cancel_right₀ _ hp]

end LogRank.JointSelect
