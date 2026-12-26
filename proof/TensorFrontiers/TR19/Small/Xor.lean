module

public import TensorFrontiers.TR19.Small.Blocks

/-! Counting the retained entries one binary block at a time. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace TensorFrontiers.TR19.Small

variable {d a b c : ℕ}

private theorem xor_quot (hd : ∃ n, d = 2^n) {i : ℕ} (hi : i < d) (j : ℕ) :
    (i ^^^ j) / d = j / d := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hi, Nat.zero_xor]

private theorem xor_translate (hd : ∃ n, d = 2^n) {i : ℕ} (hi : i < d) (j k : ℕ) :
    i ^^^ (k*d + j) = k*d + (i ^^^ j) := by
  have hp : 0 < d := Nat.zero_lt_of_lt hi
  have hm : (i ^^^ (k*d + j)) % d = (i ^^^ j) % d := by
    obtain ⟨l,rfl⟩ := hd
    rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow, Nat.add_comm (k * _),
      Nat.add_mul_mod_self_right]
  calc
    _ = _ := (Nat.mod_add_div (i ^^^ (k*d + j)) d).symm
    _ = k*d + ((i ^^^ j) % d + d*((i ^^^ j) / d)) := by
      rw [hm,xor_quot hd hi,xor_quot hd hi,Nat.add_comm (k * _),Nat.add_mul_div_right _ _ hp]
      ring
    _ = _ := by rw [Nat.mod_add_div]

private theorem row_count (hd : ∃ n, d = 2^n) {i : ℕ} (hi : i < d) (hbc : b ≤ c) :
    (∑ j : Fin b, if (i ^^^ j.val) < c then 1 else 0) =
      b / d * d + (∑ j : Fin (b % d),
        if (i ^^^ j.val) < min d (b % d + (c - b)) then 1 else 0) := by
  have hp : 0 < d := Nat.zero_lt_of_lt hi
  have hb : b / d * d + b % d = b := by rw [Nat.add_comm, Nat.mod_add_div']
  have h₁ : (∑ j ∈ range (b / d * d), if (i ^^^ j) < c then 1 else 0) =
      b / d * d := by
    trans ∑ _j ∈ range (b / d * d), 1
    · refine sum_congr rfl fun j hj => ?_
      have h : (i ^^^ j) / d < b / d := by
        rw [xor_quot hd hi, Nat.div_lt_iff_lt_mul hp]
        exact mem_range.mp hj
      rw [Nat.div_lt_iff_lt_mul hp] at h
      exact ite_eq_left (h.trans_le (by omega))
    simp
  rw [Fin.sum_univ_eq_sum_range (fun j => if (i ^^^ j) < c then 1 else 0) b,
    Fin.sum_univ_eq_sum_range (fun j => if (i ^^^ j) < min d (b % d + (c-b)) then 1 else 0)
      (b % d)]
  conv_lhs => arg 1; rw [← hb]
  rw [sum_range_add,h₁]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [xor_translate hd hi]
  have hlt : (i ^^^ j) < d := by
    obtain ⟨k,rfl⟩ := hd
    exact Nat.xor_lt_two_pow hi ((mem_range.mp hj).trans (Nat.mod_lt _ hp))
  split_ifs <;> omega

theorem tiled_score (hd : ∃ n, d = 2^n) (ha : a ≤ d) (hbc : b ≤ c) :
    tiled d a b c = score a b c := by
  unfold tiled score
  simp_rw [fun i : Fin a => row_count hd (i.isLt.trans_le ha) hbc]
  rw [sum_add_distrib]
  simp

theorem score_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : 0 < score a b c := by
  unfold score
  exact sum_pos' (by intros; omega) ⟨⟨0, ha⟩, mem_univ _,
    sum_pos' (by intros; omega) ⟨⟨0, hb⟩,mem_univ _, by simp [hc]⟩⟩

end TensorFrontiers.TR19.Small
