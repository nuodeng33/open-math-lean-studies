module

public import LogRank.PrismWeight

/-! Postselection on either summand is allowed. The small loss bound implies a lower bound on every sumset. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Prism

open Finset Real
open scoped Classical
open LogRank.Spread LogRank.Fork LogRankConjecture
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {n k r m t : ℕ} {a b : ℝ}

/-- Spectral expansion at every density, charged inversely in that density. -/
def Expands (S : Finset G) (k : ℕ) : Prop :=
  ∀ (p q : Law G) (b : ℝ), supp p ⊆ S → 0 ≤ b → (∀ x, b * p.val x ≤ 1) →
    ((k:ℝ)+1) * (b * Fork.loss p q) ≤
      6172 * (S.card:ℝ) * (log (2*(S.card:ℝ)) + H q)

theorem expands_empty : Expands (∅ : Finset G) k := by
  intro p q b h
  exact ((supp_ne p).mono h).ne_empty rfl |>.elim

theorem expands_of_image {S T : Finset G} (hs : S.Nonempty) (P : G → G)
    (hp : ∀ q, ((k:ℝ)+1) * Fork.loss (law (uniformOn S hs) P) q ≤
      3086 * (H (uniformOn S hs) + H q))
    (ht : T ⊆ S.image P) (hc : S.card ≤ 2 * T.card) : Expands T k := by
  intro p q b h hb hx
  have hs₀ : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr hs
  have hs₁ : (S.card:ℝ) ≤ 2*(T.card:ℝ) := by exact_mod_cast hc
  have hl := Real.log_le_log (zero_lt_one.trans_le hs₀) hs₁
  have hh := hp q
  rw [uniform_entropy] at hh
  refine (mul_le_mul_of_nonneg_left (covered hs P p q (h.trans ht) hb hx)
    (by positivity : (0:ℝ) ≤ k+1)).trans ?_
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
  calc
    _ ≤ 2 * (T.card:ℝ) * (3086 * (log (2*(T.card:ℝ)) + H q)) :=
      mul_le_mul hs₁ (mul_le_mul_of_nonneg_left (add_le_add_left hl _) (by norm_num))
        (mul_nonneg (by norm_num) (add_nonneg (log_nonneg hs₀) (entropy_nn _))) (by positivity)
    _ = _ := by ring

theorem Expands.sumset {S U B : Finset G} (h : Expands S k)
    (hus : U ⊆ S) (hu : U.Nonempty) (hb : B.Nonempty) :
    ((k:ℝ)+1) * ((U.card:ℝ) * (log (U.card:ℝ) + log (B.card:ℝ) -
      log ((sums U B).card:ℝ))) ≤
    6172 * (S.card:ℝ) * (log (2*(S.card:ℝ)) + log (B.card:ℝ)) := by
  have hc : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hu
  have hm (x : G) : (U.card:ℝ) * (uniformOn U hu).val x ≤ 1 := by
    by_cases hx : x ∈ U
    · rw [uniform_mem hu hx,mul_inv_cancel₀ hc.ne']
    simp [uniformOn,hx]
  have ht := h (uniformOn U hu) (uniformOn B hb) U.card
    (by rwa [uniform_support]) hc.le hm
  have hr := plus_support (uniformOn U hu) (uniformOn B hb)
  rw [uniform_support,uniform_support] at hr
  rw [Fork.loss,uniform_entropy,uniform_entropy] at ht
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (entropy_supp _ hr) _) hc.le)
    (by positivity : (0:ℝ) ≤ k+1)) ht

end LogRank.Prism
