module

public import LogRank.JointPickForce

/-! A high-depth table forces covariance stability for all subsequent choices in both orientations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointPick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {t L s ε θ : ℝ}

variable {f : X → Y → Bool} {w : Bool} {S U : Finset X} {T V : Finset Y} {p : ℝ}
open Moment

variable [Fintype I] [Fintype J] {z : Matrix X I ℝ} {v : Matrix Y J ℝ}

open StatePick (merit view avg_bounded avg_rank log_scale from_log)

variable [Fintype X] [Fintype Y]

set_option exponentiation.threshold 2000

def price (k r : ℕ) := Cascade.price r (8*k^1410+3) 0

theorem adversary (hk : 64 ≤ k) (hr : (commMatrix f).rank ≤ r) (hg : r ≤ 2^k)
    (hd : price k r < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      Tests g k ∧ Tests (Function.swap g) k := by
  have he : r ≤ (r+1)*4^0+1 := by simp; omega
  obtain ⟨I,J,_,_,l,e,s,m,S,T,_,hm,hc⟩ := Cascade.witness hr he hd
  let _ := hc.left.nonempty.to_subtype
  let _ := hc.right.nonempty.to_subtype
  have hx := Cascade.uniform hc (Nat.succ_pos r) hm
  have hy := Cascade.uniform hc.swap (Nat.succ_pos r) hm
  let u : ↥S ↪ X := (Function.Embedding.subtype (fun i => i ∈ S)).trans l
  let v : ↥T ↪ Y := (Function.Embedding.subtype (fun i => i ∈ T)).trans e
  rw [← Nat.zero_add (8*k^1410+3)] at hx hy
  refine ⟨↥S,↥T,inferInstance,inferInstance,inferInstance,inferInstance,u,v,?_,?_⟩
  · exact force hk hg (hx.balance (U := S) (V := T) (q := 0) (l := k^1410)
      Subset.rfl Subset.rfl (by simp) (by simp))
  exact force hk hg (hy.balance (U := T) (V := S) (q := 0) (l := k^1410)
    Subset.rfl Subset.rfl (by simp) (by simp))

theorem price_le (hk : 64 ≤ k) (hr : height r ≤ k) :
    price k r ≤ 20*k^1411 := by
  have h₀ : k ≤ k^1410 := by
    simpa using Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 1410 by decide)
  unfold price Cascade.price
  simp only [pow_zero,tsub_self,mul_zero,add_zero]
  have he : height r+1 ≤ k+1 := by omega
  have hh : 8*k^1410+3+4+height r ≤ 10*k^1410 := by omega
  have hu := Nat.mul_le_mul he hh
  rw [pow_succ k 1410]
  nlinarith only [hu, show 64*k^1410 ≤ k*k^1410 from Nat.mul_le_mul_right _ hk,hk,h₀]

end LogRank.JointPick
