module

public import LogRank.FreeSums

/-! Evaluate each subset sum at a basis of rows. The explicit
bound includes ranks zero and one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {M : Matrix X Y ℝ} {S T : Finset Y}

open Matrix

theorem read_sums [Fintype X] (M : Matrix X Y ℝ) :
    ∃ s : Fin Mᵀ.rank → X,
    ∀ A B, (∀ i, total M A (s i) = total M B (s i)) → total M A = total M B := by
  obtain ⟨s,_,hs⟩ := code_columns Mᵀ
  refine ⟨s,fun A B h => funext fun x => ?_⟩
  obtain ⟨L,hL⟩ := Scores.column_read Mᵀ s hs x
  have he (D : Finset Y) : L (fun i => total M D (s i)) = total M D x := by
    have hl : (fun i => total M D (s i)) = ∑ y ∈ D, fun i => M (s i) y := by
      ext i; simp [total]
    rw [hl,map_sum]
    simp only [total,Finset.sum_apply,Matrix.col_apply]
    exact sum_congr rfl fun y _ => hL y
  rw [← he,← he B,funext h]

theorem encode_sums [Fintype X] [Fintype Y] (h : Free (colorMatrix f b) S) :
    2^S.card ≤ (S.card+1)^(colorMatrix f b).rank := by
  let M := colorMatrix f b
  obtain ⟨s,hs⟩ := read_sums M
  let p := fun (A : ↥S.powerset) i =>
    (A.val.filter fun y => f (s i) y = b)
  let v := fun (A : ↥S.powerset) (i : Fin Mᵀ.rank) =>
    (⟨(p A i).card,Nat.lt_succ_of_le (card_le_card
      ((filter_subset _ _).trans (mem_powerset.mp A.property)))⟩ : Fin (S.card+1))
  have he (A : ↥S.powerset) i : total M A.val (s i) = ((v A i).val : ℝ) := by
    simp [total,M,v,p]
  have hi : Function.Injective v := by
    intro A B hv
    refine Subtype.ext (h _ (mem_powerset.mp A.property) _ (mem_powerset.mp B.property) ?_)
    apply hs
    intro i
    rw [he,he,hv]
  simpa only [Fintype.card_coe,card_powerset,Fintype.card_fun,Fintype.card_fin,
    rank_transpose] using Fintype.card_le_of_injective _ hi

def lengthCap (r : ℕ) := (2*height r + 4)*r

theorem length_bound (h : 2^m ≤ (m+1)^r) : m ≤ lengthCap r := by
  let t := Nat.log 2 (m+1)
  have hm : m ≤ (t+1)*r := by
    have hh : 2^m ≤ 2^((t+1)*r) := by
      rw [pow_mul]
      exact h.trans (Nat.pow_le_pow_left (lt_two_height _).le _)
    exact Nat.le_of_not_lt fun hn => hh.not_gt (Nat.pow_lt_pow_right (by decide) hn)
  suffices t < 2*height r+4 from hm.trans (Nat.mul_le_mul_right _ this)
  by_contra! hv
  have hl : t+1 ≤ 2^(t/2+1) := by
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := t/2)
    omega
  have h₁ : 2^t ≤ m+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
  have h₂ : m+1 ≤ 2^(t/2+1+height r) := by
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul hl (show r+1 ≤ 2^height r from lt_two_height _))
    rw [Nat.mul_succ]
    omega
  exact (h₁.trans h₂).not_gt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem Free.card [Fintype X] [Fintype Y] (h : Free (colorMatrix f b) S) :
    S.card ≤ lengthCap (colorMatrix f b).rank :=
  length_bound (encode_sums h)

end LogRank.Literals
