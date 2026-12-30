module

public import LogRank.VineyardTaylorPack

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression Square
open scoped Classical

variable {I J : Type} [Fintype I] {m n D : ℕ} {a : I → ℝ}

namespace Taylor

private theorem cancellation {θ : ℝ} (ht : 0 < θ) (n : ℕ) :
    amplitude θ n * (2 * (2*θ)^n) = 1 := by
  rw [amplitude,pow_succ,mul_pow,inv_pow,div_pow,one_pow]
  field_simp

theorem pack_value {X : Type} {θ : ℝ} {G : Series I}
    (hz : ∀ n, D < n → G n = 0) (ht : 0 < θ) (z : X → I → ℝ) (x : X) :
    (tensor D θ z (fun _ _ (_ : Unit) => 1) *ᵥ pack D θ G) x =
      ∑ n : Fin D, ∑ w, G (n.val+2) w * ∏ i, z x (w i) := by
  let f := fun n : ℕ => if n = 0 then 0 else form (G (n+1)) (z x)
  have h0 : f 0 = 0 := by simp [f]
  have hd : f D = 0 := by simp [f,form,hz _ (Nat.lt_succ_self D)]
  rw [tensor_mul]
  refine Eq.trans ?_ ((offset f h0 hd).trans ?_)
  · refine sum_congr rfl fun n _ => ?_
    by_cases hn : n.val = 0
    · simp [f,hn,pack,dotProduct]
    simp only [f,pack,ite_eq_right hn,dotProduct,Fintype.sum_unique,one_mul,form,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_left_comm (∏ i, z x (w i)) (2*(2*θ)^n.val),← mul_assoc,cancellation ht]
    ring
  exact sum_congr rfl fun n _ => by simp only [f,ite_eq_right (Nat.succ_ne_zero n.val),form]

end Taylor

variable {X : Type} {θ : ℝ}

/-- The remainder is represented using a trivial auxiliary label in the joint dictionary. -/
theorem taylor_joint (D : ℕ) (F : Series I) (ha : en a ≤ 1) (z : X → I → ℝ)
    (ht : 0 < θ) (hθ : (1+2*θ)^D ≤ 4) :
    ∃ (c : ℝ) (b : I → ℝ) (u : Joint I Unit D → ℝ),
      (∀ x, value D F (z x - a) =
        c + z x ⬝ᵥ b + (tensor D θ z (fun _ _ (_ : Unit) => 1) *ᵥ u) x) ∧
      (∀ v, HasDerivAt (fun h : ℝ => value D F (h • v - a)) (v ⬝ᵥ b) 0) ∧
      en b ≤ ((D:ℝ)+1)^3 * ∑ n ∈ range (D+1), en (F n) ∧
      en u ≤ 256*θ^2*((D:ℝ)+1)^5 * ∑ n ∈ range (D+1), en (F n) := by
  obtain ⟨G,hg,hv,hd,he,htail⟩ := taylor D F ha
  refine ⟨G 0 default, coeff₁ G, Taylor.pack D θ G, ?_, hd, he, ?_⟩
  · intro x
    rw [hv,value_split G hg,Taylor.pack_value hg ht]
  rw [Taylor.pack_energy hg θ]
  exact (mul_le_mul_of_nonneg_left (htail (2*θ) (by positivity) hθ)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end LogRank.Vineyard
