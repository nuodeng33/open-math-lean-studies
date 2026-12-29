module

public import LogRank.ErasureSauer
public import LogRank.SignalLaw

/-! One fixed word has a product generating function against all binary targets. A whole library pays its cardinality only once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

open Real

def hit (b c : Bool) : ℝ := if b=c then 1 else 0

def score (w v : Fin n → Bool) : ℝ := ∑ i, hit (w i) (v i)

def unpack (P : Finset (Fin n)) (i : Fin n) : Bool := decide (i ∈ P)

theorem unpack_word (f : X → Y → Bool) (l : Fin n ↪ X) (y : Y) :
    unpack (word f l y) = fun i => f (l i) y := by
  funext i
  simp [unpack]

theorem reward_sum (v : Fin n → Bool) (t : ℝ) :
    (∑ w : Fin n → Bool, exp (t * score w v)) = (1+exp t)^n := by
  let F (i : Fin n) (b : Bool) := exp (t*hit b (v i))
  have hx (i : Fin n) : ∑ b, F i b = 1+exp t := by
    cases hi : v i <;> simp [F,hit,hi,add_comm]
  simp only [score,mul_sum,Real.exp_sum]
  change (∑ w : Fin n → Bool, ∏ i, F i (w i)) = _
  rw [← Fintype.prod_sum]
  simp only [hx,prod_const,card_univ,Fintype.card_fin]

theorem library_reward (D : Finset (Finset (Fin n))) (v : (Fin n → Bool) → Fin n → Bool)
    (hv : ∀ w, ∃ P ∈ D, unpack P = v w) (t : ℝ) :
    ∑ w, exp (t * score w (v w)) ≤ D.card*(1+exp t)^n := by
  calc
    _ ≤ ∑ w, ∑ P ∈ D, exp (t*score w (unpack P)) := by
      apply sum_le_sum
      intro w _
      obtain ⟨P,hP,he⟩ := hv w
      rw [← he]
      exact single_le_sum (f := fun P => exp (t*score w (unpack P)))
        (fun _ _ => (exp_pos _).le) hP
    _ = _ := by rw [sum_comm];simp [reward_sum]

end LogRank.Erasure
