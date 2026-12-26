module

public import TaperedConstruction.BaseValues

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

def block {R : Type*} [CommRing R] (w n : ℕ) (f : ℕ → R[X]) :=
  ∑ j ∈ Finset.range n, X^(j*w) * f j

variable {R : Type*} [CommRing R]

theorem block_merge (w n m : ℕ) (f : ℕ → R[X]) :
    block w (n+m) f = block w n f + X^(n*w) * block w m (fun i => f (n+i)) := by
  rw [block,block,block,Finset.sum_range_add,Finset.mul_sum]
  apply congrArg (_ + ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_mul,pow_add,mul_assoc]

theorem block_step (w n : ℕ) (f : ℕ → R[X]) :
    block w (n+1) f = f 0 + X^w * block w n (fun j => f (j+1)) := by
  rw [add_comm n,block_merge]
  simp [block,Nat.add_comm]

theorem block_flat (w M C : ℕ) (f : ℕ → R[X]) :
    block (C*w) M (fun i => block w C (fun j => f (i*C+j))) = block w (M*C) f := by
  induction M with
  | zero => simp [block]
  | succ M ih =>
    rw [Nat.succ_mul,block_merge w (M*C),← ih]
    conv_lhs => rw [block,Finset.sum_range_succ]
    rw [Nat.mul_assoc]
    rfl

variable {ι : Type*} {V : Bank ι} {r n w d : ℕ}

theorem origin_block (w n : ℕ) (f : ℕ → Formal ι) :
    origin (block w n f) = block w n (fun j => origin (f j)) := by
  have h (a : ℕ) : origin (X^a : Formal ι) = X^a := by simp [origin]
  simp [block,h]

theorem variation_block (i : ι) (w n : ℕ) (f : ℕ → Formal ι) :
    variation i (block w n f) = block w n (fun j => variation i (f j)) := by
  have ho (a : ℕ) : origin (X^a : Formal ι) = X^a := by simp [origin]
  have hv (a : ℕ) : variation i (X^a) = 0 := by
    simpa only [fixed_power] using variation_fixed i (X^a)
  simp [block,variation_mul,ho,hv]

theorem block_horner (x : X^w ∈ V) {f : ℕ → Formal ι} (h : ∀ j < n, Usable V d (f j))
    (hr : n*w+d ≤ r) :
    ∃ W, Build r V n W ∧ Usable W (n*w+d) (block w n f) := by
  induction n generalizing f with
  | zero => exact ⟨V,.stay _,by simp only [block,Finset.range_zero,Finset.sum_empty]; exact .zero⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hr ⊢
    obtain ⟨U,hu,hq⟩ := ih (f := fun j => f (j+1)) (fun j hj => h _ (by omega)) (by omega)
    have hd : (X^w * block w n (fun j => f (j+1))).natDegree ≤ n*w+w+d := by
      apply (natDegree_mul_le ..).trans
      rw [natDegree_X_pow]
      have := hq.degree
      omega
    have hw := Build.gate (hu.include x) hq.mem (hd.trans hr)
    refine ⟨_,hu.then_do hw,?_⟩
    rw [block_step]
    exact (((h _ (Nat.zero_lt_succ _)).transport (hu.include.trans hw.include)).weaken
      (by omega)).add ⟨new_mem _ _,hd⟩

end
end MultiplicationBudget.TaperedConstruction
