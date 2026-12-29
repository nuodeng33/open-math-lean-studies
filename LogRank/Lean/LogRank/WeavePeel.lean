module

public import LogRank.WeavePacket
public import LogRank.WeaveChange

/-! Subtract all extra crossings by strong induction. The loss is linear in the joint normalized degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype I] {a : X → I → ℝ} {b₀ : Y → I → ℝ}

def remainder (a : X → I → ℝ) (b₀ : Y → I → ℝ) (t : ℝ) (m n : ℕ) :=
  ∑ j ∈ range (min m n), weight m n t (j+1) •
    turn (j+1) (layer a b₀ (m-(j+1)) (n-(j+1)))

theorem identity (a : X → I → ℝ) (b₀ : Y → I → ℝ) (t : ℝ) (m n : ℕ) :
    layer a b₀ m n = joined a b₀ t m n + -remainder a b₀ t m n := by
  funext p q
  rw [Pi.add_apply,Pi.add_apply,Pi.neg_apply,Pi.neg_apply,joined,sum_range_succ',weight_zero]
  simp only [remainder,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,turn,show Even (0 : ℕ) from ⟨0,rfl⟩,ite_true,
    Nat.sub_zero,one_mul,add_comm _ (layer a b₀ m n p q),add_neg_cancel_right]

theorem pay_tail (a : X → I → ℝ) (b₀ : Y → I → ℝ)
    (h : size m n t ≤ ρ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1/4)
    (ih : ∀ i < m, ∀ j, size i j t ≤ ρ → Aligned (layer a b₀ i j) i j (1+4*ρ)) :
    Aligned (remainder a b₀ t m n) m n (4*ρ/3*(1+4*ρ)) := by
  apply Aligned.mono (α := ∑ j ∈ range (min m n),ρ^(j+1)*(1+4*ρ))
  · apply Aligned.sum
    intro j hj
    obtain ⟨hm,hn⟩ := lt_min_iff.mp (mem_range.mp hj)
    have he := ih (m-(j+1)) (by omega) (n-(j+1))
      ((size_mono (Nat.sub_le ..) (Nat.sub_le ..)).trans h)
    exact (he.turn (j+1)).scale (weight_nn _ _ _ _)
      (payment h hm hm) (payment h hm hn) (by positivity)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (tail h₀ h₁ _) (by positivity)

theorem UnitPair.aligned (hc : UnitPair a b₀ t)
    (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1/4) (h : size m n t ≤ ρ) :
    Aligned (layer a b₀ m n) m n (1+4*ρ) := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    have hj : Aligned (joined a b₀ t m n) m n (1+4*ρ/3) :=
      ⟨_,inferInstance,_,_,fun p => hc.first_sq p h h₀ h₁,
        fun q => hc.last_sq q h h₀ h₁,fun p q => hc.crossed p q m n⟩
    have hr := pay_tail a b₀ h h₀ h₁ (fun i hi _ h => ih i hi h)
    rw [identity a b₀ t]
    exact (hj.add hr.neg).mono (by nlinarith only [mul_le_mul_of_nonneg_right h₁ h₀])

end LogRank.Weave
