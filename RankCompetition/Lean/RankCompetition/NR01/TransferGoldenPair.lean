module

public import RankCompetition.NR01.TransferMenuBound

/-! Two dictionaries of total size r suffice for the counting
argument when neither uses more than five sevenths of the labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

lemma golden_upper : goldenRatio ≤ 40451 / 25000 := by
  nlinarith [goldenRatio_sq]

lemma places_real (a : ℕ) : (places a : ℝ) ≤ goldenRatio ^ a := by
  have hp := goldenRatio_pos
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))

def smallCap : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 6
  | 5 => 10
  | 6 => 17
  | 7 => 29
  | 8 => 46
  | 9 => 76
  | _ => 122

lemma small_bound (a : ℕ) (ha : a ≤ 10) : places a ≤ smallCap a := by
  by_cases he : a ≤ 5
  · exact le_trans (min_le_left _ _) (by interval_cases a <;> decide)
  have hp := (places_real a).trans (pow_le_pow_left₀ goldenRatio_pos.le golden_upper a)
  have hq : (40451 / 25000 : ℝ)^a < (smallCap a : ℝ) + 1 := by
    have hu : 6 ≤ a := by omega
    interval_cases a <;> norm_num [smallCap]
  have hh : (places a : ℝ) < ((smallCap a + 1 : ℕ) : ℝ) := by
    push_cast
    exact hp.trans_lt hq
  exact Nat.le_of_lt_succ (by exact_mod_cast hh)

lemma small_two (a b : ℕ) (ha : 7*a ≤ 5*(a+b)) (hb : 7*b ≤ 5*(a+b))
    (hl : 3 ≤ a+b) (hu : a+b ≤ 14) :
    8 * (places a + places b)^2 ≤ (8+(a+b)%2)*2^(a+b) := by
  have hh : ∀ i j : Fin 11, 7*i.val ≤ 5*(i.val+j.val) →
      7*j.val ≤ 5*(i.val+j.val) → 3 ≤ i.val+j.val → i.val+j.val ≤ 14 →
      8*(smallCap i.val + smallCap j.val)^2 ≤ (8+(i.val+j.val)%2)*2^(i.val+j.val) := by
    decide
  have ha' : a ≤ 10 := by omega
  have hb' : b ≤ 10 := by omega
  exact (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left
    (Nat.add_le_add (small_bound _ ha') (small_bound _ hb')) 2)).trans
      (hh ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb hl hu)

def endpointCount (r : ℕ) := (81/50:ℝ)^(5*r/7) + (81/50:ℝ)^(r-5*r/7)

lemma endpoint_step (r : ℕ) : endpointCount (r+14) ≤ 128 * endpointCount r := by
  rw [endpointCount,endpointCount,
    show 5*(r+14)/7=5*r/7+10 by omega,
    show r+14-(5*r/7+10)=r-5*r/7+4 by omega,pow_add,pow_add,mul_add]
  apply add_le_add
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

lemma endpoints (r : ℕ) (hr : 15 ≤ r) : (endpointCount r)^2 ≤ 2^r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h : r ≤ 28
    · interval_cases r <;> norm_num [endpointCount]
    let m := r-14
    have hm : 15 ≤ m := by unfold m;omega
    have he := ih m (by unfold m;omega) hm
    rw [show r=m+14 by unfold m;omega]
    apply (pow_le_pow_left₀ (by unfold endpointCount;positivity) (endpoint_step m) 2).trans
    rw [mul_pow,pow_add]
    linarith only [he]

lemma golden_extreme (a b m : ℕ) (ha : a ≤ m) (hb : b ≤ m) (hl : m ≤ a+b) :
    goldenRatio ^ a + goldenRatio ^ b ≤ goldenRatio ^ m + goldenRatio ^ (a+b-m) := by
  have h₁ := pow_le_pow_right₀ one_lt_goldenRatio.le ha
  have h₂ := pow_le_pow_right₀ one_lt_goldenRatio.le hb
  have he := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
  apply (mul_le_mul_iff_left₀ (pow_pos goldenRatio_pos m)).mp
  have hh : goldenRatio ^ (a+b-m) * goldenRatio ^ m = goldenRatio^a * goldenRatio^b := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel hl]
  linarith only [he,hh]

lemma two_bound (a b : ℕ) (ha : 7*a ≤ 5*(a+b)) (hb : 7*b ≤ 5*(a+b))
    (hl : 3 ≤ a+b) :
    8 * (places a + places b)^2 ≤ (8+(a+b)%2)*2^(a+b) := by
  by_cases h : a+b ≤ 14
  · exact small_two a b ha hb hl h
  have hu : ((places a + places b : ℕ) : ℝ) ≤ endpointCount (a+b) := by
    rw [Nat.cast_add,endpointCount]
    have ht : goldenRatio ≤ 81/50 := golden_upper.trans (by norm_num)
    exact (add_le_add (places_real a) (places_real b)).trans
      ((golden_extreme a b (5*(a+b)/7) (by omega) (by omega) (by omega)).trans
        (add_le_add (pow_le_pow_left₀ goldenRatio_pos.le ht _)
          (pow_le_pow_left₀ goldenRatio_pos.le ht _)))
  have he := (pow_le_pow_left₀ (by positivity) hu 2).trans (endpoints (a+b) (by omega))
  exact Nat.mul_le_mul (by omega) (by exact_mod_cast he)

end RankCompetition.NR01.Transfer
