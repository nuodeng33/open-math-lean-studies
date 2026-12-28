module

public import Pools.Matching

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {S Ω : Type} [Fintype S] [Nonempty S] [Fintype Ω]
  {h m r u : ℕ} {Y : S → ℕ} {X : Ω → Fin m → ℕ} {ρ B w c : ℝ}

def countSmall (r : ℕ) (x : Fin m → ℕ) := ∑ i, bit (x i ≤ r)

def countEqual (h : ℕ) (x : Fin m → ℕ) :=
  ∑ e : Entries h → Fin m, guarded true e (equal (x ∘ e))

lemma countSmall_nonneg (r : ℕ) (x : Fin m → ℕ) : 0 ≤ countSmall r x :=
  Finset.sum_nonneg fun _ _ => bit_nonneg _

lemma guarded_nonneg {A B : Type} {z : ℝ} (top : Bool) (p : A → B) (hz : 0 ≤ z) :
    0 ≤ guarded top p z := by unfold guarded;split <;>first | assumption | rfl

lemma countEqual_nonneg (h : ℕ) (x : Fin m → ℕ) : 0 ≤ countEqual h x :=
  Finset.sum_nonneg fun _ _ => guarded_nonneg _ _ (bit_nonneg _)

lemma Compared.small_bound (cmp : Compared u w c Y X)
    (arity : 4 ≤ u) (cap : ∀ a, atom Y a ≤ ρ) (pos : 0 ≤ ρ)
    (scale : ((r:ℝ)+1)*ρ ≤ B) (cost : 1 ≤ B*w^4) (ww : 1 ≤ w) :
    (𝔼 ω, countSmall r (X ω)) ≤ (m:ℝ)*(c*B) := by
  have point (i : Fin m) : (𝔼 ω, bit (X ω i ≤ r)) ≤ c*B := by
    have h := cmp Unit (by simpa using arity) (fun _ => i) (fun _ _ _ => Subsingleton.elim ..)
      (small r) B (fun _ => bit_nonneg _) (small_test cap pos scale cost ww)
    simpa only [Fintype.card_unit,pow_one,small,Function.comp_apply] using h
  unfold countSmall
  rw [Finset.expect_sum_comm]
  apply (Finset.sum_le_sum (fun i _ => point i)).trans_eq
  rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma Compared.equal_bound (cmp : Compared u w c Y X)
    (arity : 8*(h+1) ≤ u) (cap : ∀ a, atom Y a ≤ ρ) (pos : 0 ≤ ρ)
    (cost : 1 ≤ ρ*w^8) (ww : 1 ≤ w) (cp : 0 ≤ c) :
    (𝔼 ω, countEqual h (X ω)) ≤ ((m:ℝ)*c)^(2*(h+1))*ρ^h := by
  have card : Fintype.card (Entries h) = 2*(h+1) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]
  have point (e : Entries h → Fin m) :
      (𝔼 ω, guarded true e (equal (X ω ∘ e))) ≤ c^(2*(h+1))*ρ^h := by
    by_cases ok : Allowed true e
    · simp only [guarded_good ok]
      have h' := cmp (Entries h) (by omega) e (ok rfl) equal _ (fun _ => bit_nonneg _)
        (equal_test cap pos cost ww)
      rwa [card] at h'
    simp only [guarded,ite_eq_right ok,expect_const_zero]
    positivity
  unfold countEqual
  rw [Finset.expect_sum_comm]
  apply (Finset.sum_le_sum (fun e _ => point e)).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,card,
    Nat.cast_pow,mul_pow,mul_assoc]

end
end MultiplicationBudget.Pools
