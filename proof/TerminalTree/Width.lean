module

public import TerminalTree.First

@[expose] public section
namespace MultiplicationBudget.TerminalTree
open Packing Pools Specialization Finset
noncomputable section

variable {f d m u : ℕ} {w : ℝ}

def gates : ℕ → ℕ → ℕ
  | 0,m => m
  | d+1,m => gates d (16*m)+m

def depthCost : ℕ → ℝ
  | 0 => 2
  | d+1 => 8*depthCost d ^ 2

def comparison (d : ℕ) := 8*depthCost d ^ 4

theorem depthCost_pos (d : ℕ) : 1 ≤ depthCost d := by
  induction d with
  | zero => norm_num [depthCost]
  | succ d ih =>
    rw [depthCost]
    nlinarith [one_le_pow₀ (n := 2) ih]

theorem comparison_pos (d : ℕ) : 1 ≤ comparison d :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (depthCost_pos _))

lemma scale (d m : ℕ) : 16^d*(16*m) = 16^(d+1)*m := by rw [pow_succ,mul_assoc]

theorem gate_bound (d m : ℕ) : gates d m + m ≤ 2*(16^d*m) := by
  induction d generalizing m with
  | zero => simp [gates,two_mul]
  | succ d ih =>
    rw [gates,←scale]
    have := ih (16*m)
    omega

lemma accept (top : Bool) (live : 0 < m) (few : f ≤ m) :
    Room top m f (1/((16*m:ℕ):ℝ)) 2 := by
  have h : reject top m f ≤ 8*m := by cases top <;>simp [reject,extra] <;>omega
  refine ⟨by positivity,by norm_num,?_⟩
  have bound : (reject top m f:ℝ)*(1/((16*m:ℕ):ℝ)) ≤ 1/2 := by
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show reject top m f*2 ≤ 16*m by omega)
  linarith only [bound]

def Economy (d m u : ℕ) (w : ℝ) := w^2*(2*((2^d*u:ℕ):ℝ)) ≤ m

lemma Economy.previous (h : Economy (d+1) m u w) : Economy d (16*m) (2*u) w := by
  unfold Economy at h ⊢
  rw [pow_succ (2:ℕ) d,mul_assoc (2^d:ℕ)] at h
  exact h.trans (Nat.cast_le.mpr (by omega))

lemma Economy.overhead (h : Economy d m u w) (live : 0 < m) :
    Pools.overhead w u (16*m) ≤ 2 := by
  have mul : (u:ℝ) ≤ ((2^d*u:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_left u (by positivity))
  rw [Pools.overhead,←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  unfold Economy at h
  refine le_trans ?_ (h.trans ?_)
  · gcongr
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) m]

end
end MultiplicationBudget.TerminalTree
