module

public import LogRank.SlotMenuTrade

/-! One-letter specialization of the quantitative competition theorem. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMenu

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StructureCompetition SlotMove
variable {D T : Type} {s t ε Γ : ℝ} {j : ℕ}

open SlotMix

theorem bit_fit (hn : 16 ≤ n) : 12*n+2 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- At the bit length of one letter, even exponentially many fixed choices
can have error at least a half. A finite adaptive list attains zero. -/
theorem exponential (hn : 16 ≤ n) :
    let k := 12*n + 2
    W_inf (fun z : Members n k => attainable k z) (target n) = 0 ∧
    1/2 ≤ cost n k k (2^(3*n)) ∧ cost n k k (slots n) = 0 := by
  let k := 12*n+2
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (by unfold k; omega : 1 ≤ k)
  have hv : 2^(3*n)*k ≤ letters n :=
    (Nat.mul_le_mul_left _ (bit_fit hn)).trans_eq (by rw [← pow_add,letters]; congr 1; omega)
  have hb : 2*k ≤ letters n := (Nat.mul_le_mul_right k
    (show 2 ≤ 2^(3*n) from by
      exact (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).trans hv
  obtain ⟨ha,_,he,_⟩ := tradeoff (k := k) hn le_rfl hb
  exact ⟨ha,he _ (Nat.one_le_pow _ _ (by decide)) hv,upper (h := 1) (by simp) (by simp) hk⟩

end LogRank.SlotMenu
