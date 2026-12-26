module

public import TR03.OffCarry
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The overlap distribution of two independent volume-weighted
sets. All sums retain singular choices with zero weight. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Angle
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι} {S : Finset ι} {r d j : ℕ}

def extSum (P : Sq ι) (r : ℕ) (S : Finset ι) :=
  ∑ B ∈ powersetCard r univ, if S ⊆ B then minor P B else 0

theorem projection_extension (hp : Projection P) (S : Finset ι) :
    ∑ i ∈ Sᶜ, minor P (insert i S) = minor P S * (P.trace-S.card) := by
  by_cases hs : minor P S = 0
  · have hz (i) : minor P (insert i S) = 0 :=
      singular_extension hp.psd hs (subset_insert _ _)
    simp [hz,hs]
  rw [← sum_attach Sᶜ]
  simp only [minor_one hs,← mul_sum,attach_eq_univ]
  rw [← contract_trace hp hs]
  rfl

theorem count_supersets (P : Sq ι) (r : ℕ) (S : Finset ι) :
    ∑ i ∈ Sᶜ, extSum P r (insert i S) = extSum P r S * ((r:ℝ)-S.card) := by
  unfold extSum
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun B hB => ?_
  by_cases hs : S ⊆ B
  · have he : (Sᶜ.filter fun i => insert i S ⊆ B) = B \ S := by
      ext i
      have hx : insert i S ⊆ B ↔ i ∈ B := ⟨fun h => h (mem_insert_self _ _),fun h => by
        intro t ht
        rcases mem_insert.mp ht with rfl|ht
        · exact h
        · exact hs ht⟩
      simp [hx,and_comm]
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,
      Nat.cast_sub (card_le_card hs),(mem_powersetCard.mp hB).2,ite_eq_left hs,mul_comm]
  have hx (i : ι) : ¬ insert i S ⊆ B := fun h => hs ((subset_insert _ _).trans h)
  simp [hs,hx]

theorem sum_ext (hp : Projection P) (ht : P.trace = (r:ℝ)) (S : Finset ι)
    (hs : S.card ≤ r) : extSum P r S = minor P S := by
  suffices ∀ h : ℕ, ∀ C : Finset ι, C.card+h=r → extSum P r C = minor P C by
    exact this (r-S.card) S (by omega)
  intro h
  induction h with
  | zero =>
    intro C hc
    rw [Nat.add_zero] at hc
    have hC : C ∈ powersetCard r (univ : Finset ι) :=
      mem_powersetCard.mpr ⟨subset_univ _,hc⟩
    rw [extSum,sum_eq_single_of_mem C hC,ite_eq_left (Subset.refl _)]
    intro B hB hn
    exact ite_eq_right (fun h => hn (eq_of_subset_of_card_le h (by
      rw [hc,(mem_powersetCard.mp hB).2])).symm)
  | succ h ih =>
    intro C hc
    have hl : C.card < r := by omega
    have he : ∑ i ∈ Cᶜ, extSum P r (insert i C) = ∑ i ∈ Cᶜ, minor P (insert i C) := by
      refine sum_congr rfl fun i hi => ih _ ?_
      rw [card_insert_of_notMem (mem_compl.mp hi)]
      omega
    rw [count_supersets,projection_extension hp,ht] at he
    exact mul_right_cancel₀ (sub_pos.mpr (Nat.cast_lt.mpr hl : (C.card:ℝ)<r)).ne' he


theorem overlap_pair (P : Sq ι) (j : ℕ) (B C : Finset ι) :
    (∑ S ∈ powersetCard j univ,
      (if S ⊆ B then minor P B else 0) * (if S ⊆ C then minor P C else 0)) =
    (((B ∩ C).card.choose j : ℕ) : ℝ) * (minor P B * minor P C) := by
  have he : (powersetCard j (univ : Finset ι)).filter (fun S => S ⊆ B ∩ C) =
      powersetCard j (B ∩ C) := by
    ext S
    simp [mem_powersetCard,and_comm]
  have hx (S : Finset ι) :
      (if S ⊆ B then minor P B else 0) * (if S ⊆ C then minor P C else 0) =
      if S ⊆ B ∩ C then minor P B * minor P C else 0 := by
    by_cases hb : S ⊆ B <;> by_cases hc : S ⊆ C <;>
      simp [subset_inter_iff,hb,hc]
  simp_rw [hx]
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,card_powersetCard]

theorem overlap (hp : Projection P) (ht : P.trace = (r:ℝ)) (hj : j ≤ r) :
    layer j P =
      ∑ B ∈ powersetCard r univ, ∑ C ∈ powersetCard r univ,
        (((B ∩ C).card.choose j : ℕ) : ℝ) * (minor P B * minor P C) := by
  unfold layer
  have he (S : Finset ι) (hS : S ∈ powersetCard j (univ : Finset ι)) :
      minor P S ^ 2 = extSum P r S * extSum P r S := by
    rw [sum_ext hp ht S (by rw [(mem_powersetCard.mp hS).2];exact hj),sq]
  rw [sum_congr rfl he]
  unfold extSum
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun C _ => overlap_pair P j B C


def shell (P : Sq ι) (r j : ℕ) :=
  ∑ B ∈ powersetCard r univ, ∑ C ∈ powersetCard r univ,
    if (B ∩ C).card = j then minor P B * minor P C else 0

theorem shell_le (hp : Projection P) (ht : P.trace = (r:ℝ)) (hj : j ≤ r) :
    shell P r j ≤ layer j P := by
  rw [overlap hp ht hj]
  refine sum_le_sum fun B _ => sum_le_sum fun C _ => ?_
  by_cases hbc : (B ∩ C).card = j
  · simp [hbc]
  rw [ite_eq_right hbc]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (principal_psd hp.psd B).det_nonneg (principal_psd hp.psd C).det_nonneg)

def meanTwo (P : Sq ι) (r k : ℕ) :=
  4 * shell P r (r-2) / (((r:ℝ)*k)^2 * layer r P)

theorem mean_two_bound {k : ℕ} (hd : 1 ≤ d) (hdr : d < r) (hk : 1 ≤ k)
    (hp : Projection P) (ht : P.trace = (r:ℝ)) (hn : k+r=Fintype.card ι) :
    6 * meanTwo P r k ≤ (((k:ℝ) + d + 1) / k * (((d:ℝ)+2)/d))^2 := by
  have h₀ := shell_le hp ht (Nat.sub_le r 2)
  have h₁ := two_layers hd hdr hp ht hn
  have h₂ : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h₃ : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have h₄ : (0:ℝ) < r := Nat.cast_pos.mpr (show 0 < r by omega)
  have h₅ := Cof.mass_positive hp ht
  have h₆ : (r:ℝ)*(r-1:ℝ)*(k+d:ℝ)*(k+d+1:ℝ)*(d+2:ℝ)^2*layer r P ≤
      (r:ℝ)*r*(k+d+1:ℝ)*(k+d+1:ℝ)*(d+2:ℝ)^2*layer r P := by
    have hr : (0:ℝ) ≤ r-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ r by omega))
    gcongr (r:ℝ) * ?_ * ?_ * (k+d+1:ℝ) * (d+2:ℝ)^2 * layer r P <;> linarith
  unfold meanTwo
  field_simp
  linarith only [h₁.trans h₆,mul_le_mul_of_nonneg_left h₀ (sq_nonneg (d:ℝ))]


theorem mean_two_estimate {k : ℕ} (hd : 1 ≤ d) (hdr : d < r) (hk : d*d ≤ k)
    (hp : Projection P) (ht : P.trace = (r:ℝ)) (hn : k+r=Fintype.card ι) :
    6 * meanTwo P r k ≤ 1 + 80/(d:ℝ) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (d:ℝ)*d ≤ k := by exact_mod_cast hk
  have hd₀ : (0:ℝ) < d := by positivity
  have hk₀ : (0:ℝ) < k := by nlinarith
  refine (mean_two_bound hd hdr (Nat.cast_pos.mp hk₀) hp ht hn).trans ?_
  have hb : ((k:ℝ)+d+1)/k ≤ ((d:ℝ)+2)/d := by
    rw [div_le_div_iff₀ hk₀ hd₀]
    nlinarith
  have hu : ((d:ℝ)+2)/d ≤ 3 := by
    rw [div_le_iff₀ hd₀]
    linarith
  let a := ((d:ℝ)+2)/d
  have h₀ : 0 ≤ a := by unfold a; positivity
  have h₁ : a ^ 2 ≤ 3^2 := by gcongr
  have h₂ : (a+1)*(a^2+1) ≤ (3+1:ℝ)*(3^2+1) := by gcongr
  calc
    _ ≤ (a*a)^2 := by unfold a; gcongr
    _ = 1 + (2/(d:ℝ))*((a+1)*(a^2+1)) := by
      have he : 2/(d:ℝ) = a-1 := by unfold a;field_simp; ring
      rw [he];ring
    _ ≤ 1 + 80/(d:ℝ) := by
      have hx := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2/d)
      exact add_le_add le_rfl (hx.trans_eq (by ring))

end TR03.Angle
