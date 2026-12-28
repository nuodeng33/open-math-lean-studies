module

public import Pools.Detectors

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {S Ω : Type} [Fintype S] [Nonempty S] [Fintype Ω] [Nonempty Ω]
  {h m r u a : ℕ} {Y : S → ℕ} {X : Ω → Fin m → ℕ} {ρ B w c : ℝ}

def above (r : ℕ) (x : Fin m → ℕ) := (univ.filter fun i => r < x i).image x

lemma above_count {x : Fin m → ℕ} (inj : Function.Injective x) (r : ℕ) :
    ((above r x).card:ℝ) + countSmall r x = m := by
  have eq : (univ.filter fun i => ¬ r < x i) = (univ.filter fun i => x i ≤ r) := by
    ext;simp
  have le := Finset.card_filter_add_card_filter_not (s := univ) (fun i => r < x i)
  rw [eq,card_univ,Fintype.card_fin] at le
  rw [above,card_image_of_injective _ inj]
  unfold countSmall
  have val (i : Fin m) : bit (x i ≤ r) = if x i ≤ r then (1:ℝ) else 0 := by
    by_cases h : x i ≤ r
    · rw [bit_yes h,ite_eq_left h]
    rw [bit_no h,ite_eq_right h]
  simp only [val,Finset.sum_boole]
  exact_mod_cast le

lemma visible {x : Fin m → ℕ} (rep : Repeated (above r x) (h+1)) :
    1 ≤ countEqual h x := by
  obtain ⟨f,inj,inside,all⟩ := rep
  choose e _ eq using fun i => mem_image.mp (inside i)
  have comp : x ∘ e = f := funext eq
  have good : Function.Injective e := fun i j he => inj (by rw [←comp];exact congrArg x he)
  have ok : Allowed true e := fun _ => good
  apply le_trans _ (Finset.single_le_sum (f := fun p : Entries h → Fin m =>
    guarded true p (equal (x ∘ p))) (fun _ _ => guarded_nonneg _ _ (bit_nonneg _)) (mem_univ e))
  rw [guarded_good ok,comp,equal,bit_yes (show ∀ i : Fin h, sameDiff i f from fun i => all i.succ 0)]

lemma deterministic {x : Fin m → ℕ} (inj : Function.Injective x) (size : 2*a ≤ m)
    (forced : a ≤ (above r x).card → Repeated (above r x) (h+1)) :
    (m:ℝ) ≤ 2*countSmall r x + m*countEqual h x := by
  by_cases le : a ≤ (above r x).card
  · exact (le_mul_of_one_le_right (by positivity) (visible (forced le))).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (countSmall_nonneg ..)))
  have few : 2*((above r x).card:ℝ) ≤ m := by exact_mod_cast (show 2*(above r x).card ≤ m by omega)
  apply le_trans _ (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (countEqual_nonneg ..)))
  linarith only [few,above_count inj r]

theorem Compared.avoid (cmp : Compared u w c Y X)
    (arity : 8*(h+1) ≤ u) (cap : ∀ y, atom Y y ≤ ρ) (pos : 0 ≤ ρ)
    (scale : ((r:ℝ)+1)*ρ ≤ B) (cost : 1 ≤ B*w^4) (ww : 1 ≤ w)
    (diff : 1 ≤ ρ*w^8) (cp : 0 ≤ c)
    (small : 2*(c*B)+((m:ℝ)*c)^(2*(h+1))*ρ^h < 1)
    (inj : ∀ ω, Function.Injective (X ω)) (size : 2*a ≤ m) (live : 0 < m) :
    ∃ ω, a ≤ (above r (X ω)).card ∧ ¬ Repeated (above r (X ω)) (h+1) := by
  by_contra! forced
  have first := cmp.small_bound (by omega) cap pos scale cost ww
  have last := cmp.equal_bound arity cap pos diff ww cp
  have le := avg_ge fun ω => deterministic (inj ω) size (forced ω)
  rw [Finset.expect_add_distrib,←Finset.mul_expect,←Finset.mul_expect] at le
  linarith only [le,first,mul_le_mul_of_nonneg_left last (Nat.cast_nonneg (α := ℝ) m),
    mul_lt_mul_of_pos_left small (by exact_mod_cast live : 0 < (m:ℝ))]

end
end MultiplicationBudget.Pools
