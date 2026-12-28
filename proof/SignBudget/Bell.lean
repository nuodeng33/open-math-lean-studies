module

public import SignBudget.Model

@[expose] public section

/-!
# Positive polynomial averaging on a geometric grid

The maximizing index is used to prove the bounds. The weighted formula
does not need a case distinction in the real gap.
-/

set_option autoImplicit false
open Finset
noncomputable section
namespace SignBudget.Bell

def gap (j i : ℕ) : ℕ := j-i + (i-j)
def weight (r h : ℝ) (D J j : ℕ) : ℝ := (r^(D*j^2))⁻¹ * h^(2*D*(J-j))
def average (J : ℕ) (w e : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range (J+1), w j * e j) / (∑ j ∈ range (J+1), w j)

theorem gap_left {i j : ℕ} (h : j ≤ i) : gap j i = i-j := by unfold gap;omega
theorem gap_right {i j : ℕ} (h : i ≤ j) : gap j i = j-i := by unfold gap;omega

theorem weight_pos {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (D J j : ℕ) :
    0 < weight r h D J j := by unfold weight; positivity

theorem half_geom (n : ℕ) : ∑ j ∈ range n, (1/2:ℝ)^j ≤ 2 := by
  linarith [geom_sum_mul_neg (1/2:ℝ) n,show 0 ≤ (1/2:ℝ)^n by positivity]

theorem gaps_sum {i J : ℕ} (hi : i ≤ J) :
    ∑ j ∈ range (J+1), (1/2:ℝ)^gap j i ≤ 4 := by
  rw [show J+1=i+(J+1-i) by omega,sum_range_add]
  have hl : ∑ j ∈ range i,(1/2:ℝ)^gap j i ≤ 2 := by
    rw [← sum_range_reflect]
    apply le_trans _ (half_geom i)
    apply sum_le_sum
    intro j hj
    have := mem_range.mp hj
    rw [show gap (i-1-j) i = j+1 by unfold gap;omega, pow_succ]
    linarith [show 0 ≤ (1/2:ℝ)^j by positivity]
  have hr : ∑ j ∈ range (J+1-i),(1/2:ℝ)^gap (i+j) i ≤ 2 := by
    simpa [show ∀ j : ℕ, gap (i+j) i = j by intro j;unfold gap;omega]
      using half_geom (J+1-i)
  linarith

theorem term {w v e A c ε R : ℝ} {k : ℕ}
    (hw : 0 < w) (hv : 0 < v) (ha : 0 ≤ A) (hc : 1 ≤ c)
    (hε : 0 < ε) (hR₁ : 2*c ≤ R) (hR₂ : 8*c^2 ≤ ε * R)
    (he : e ≤ A*c^k) (hr : w * R^(k*(k-1)) ≤ v) :
    w*e ≤ w*(A*c) + A*ε*v/4 * (1/2)^k := by
  have hp : 0 < R := by linarith
  have hcp : 0 < c := by linarith
  have hmain := mul_le_mul_of_nonneg_left he hw.le
  by_cases hk : k ≤ 1
  · have hq := pow_le_pow_right₀ hc hk
    rw [pow_one] at hq
    exact le_trans (hmain.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq ha) hw.le)) (le_add_of_nonneg_right (by positivity))
  have hk' : k ≤ k*(k-1) := by
    simpa using Nat.mul_le_mul_left k (show 1 ≤ k-1 by omega)
  have hR : 2 ≤ R := by linarith
  have hwR := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ R) hk')
    hw.le).trans hr
  have hs : (c/R)^2 ≤ ε/16 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hR (mul_nonneg hε.le hp.le)]
  have hq : c/R ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
  have he' : (c/R)^k ≤ ε/4*(1/2)^k := by
    obtain ⟨q,rfl⟩ : ∃ q, k=2+q := ⟨k-2,by omega⟩
    rw [pow_add,pow_add]
    exact (mul_le_mul hs (pow_le_pow_left₀ (by positivity) hq q)
      (by positivity) (by positivity)).trans (by apply le_of_eq; ring)
  have hwc : w*c^k ≤ v * (ε/4 * (1/2)^k) := by
    have ht := mul_le_mul hwR he' (by positivity) hv.le
    rw [mul_assoc,div_pow,mul_div_cancel₀ _ (by positivity)] at ht
    exact ht
  linarith [mul_le_mul_of_nonneg_left hwc ha,
    show 0 ≤ w*(A*c) by positivity]

theorem mass_pos {J : ℕ} {w : ℕ → ℝ} (hw : ∀ j, j ≤ J → 0 < w j) :
    0 < ∑ j ∈ range (J+1), w j := by
  apply sum_pos
  · intro j hj
    exact hw _ (Nat.le_of_lt_succ (mem_range.mp hj))
  · exact nonempty_range_iff.mpr (by omega)

theorem average_le {J i : ℕ} {w e : ℕ → ℝ} {A c ε R : ℝ}
    (hi : i ≤ J) (hw : ∀ j, j ≤ J → 0 < w j)
    (ha : 0 ≤ A) (hc : 1 ≤ c) (hε : 0 < ε)
    (hR₁ : 2*c ≤ R) (hR₂ : 8*c^2 ≤ ε * R)
    (he : ∀ j, j ≤ J → e j ≤ A*c^(gap j i))
    (hr : ∀ j, j ≤ J → w j * R^(gap j i*(gap j i-1)) ≤ w i) :
    average J w e ≤ A*(c+ε) := by
  rw [average, div_le_iff₀ (mass_pos hw)]
  have hu : ∑ j ∈ range (J+1), w j*e j ≤
      ∑ j ∈ range (J+1), (w j*(A*c)+A*ε*w i/4*(1/2)^gap j i) := by
    apply sum_le_sum
    intro j hj
    have hh := Nat.le_of_lt_succ (mem_range.mp hj)
    exact term (hw _ hh) (hw _ hi) ha hc hε hR₁ hR₂ (he _ hh) (hr _ hh)
  rw [sum_add_distrib,←sum_mul,←mul_sum] at hu
  have hmax := single_le_sum (s := range (J+1)) (f := w)
    (fun j hj => (hw _ (Nat.le_of_lt_succ (mem_range.mp hj))).le)
    (mem_range.mpr (Nat.lt_succ_of_le hi))
  have hwi := hw i hi
  linarith [mul_le_mul_of_nonneg_left (gaps_sum hi)
    (show 0 ≤ A*ε*w i/4 by positivity),
    mul_le_mul_of_nonneg_left hmax (show 0 ≤ A*ε by positivity)]

theorem average_close {J i : ℕ} {w e : ℕ → ℝ} {A c ε R : ℝ}
    (hi : i ≤ J) (hw : ∀ j, j ≤ J → 0 < w j)
    (ha : 0 ≤ A) (hc : 1 ≤ c) (hε : 0 < ε)
    (hR₁ : 2*c ≤ R) (hR₂ : 8*c^2 ≤ ε * R)
    (he : ∀ j, j ≤ J → e j ≤ A*c^(gap j i))
    (hr : ∀ j, j ≤ J → w j * R^(gap j i*(gap j i-1)) ≤ w i)
    (hl : ∀ j, j ≤ J → 2-e j ≤ A*c^(gap j i)) :
    |average J w e-1| ≤ A*(c+ε)-1 := by
  have hu := average_le hi hw ha hc hε hR₁ hR₂ he hr
  have hd := average_le (e:=fun j => 2-e j) hi hw ha hc hε hR₁ hR₂ hl hr
  have hid : average J w (fun j => 2-e j) = 2-average J w e := by
    unfold average
    simp_rw [mul_sub]
    rw [sum_sub_distrib,←sum_mul,sub_div,mul_div_cancel_left₀ _ (mass_pos hw).ne']
  rw [hid] at hd
  rw [abs_le]
  constructor <;> linarith

theorem right_identity {r h : ℝ} (hr : 0 < r) {D J i k : ℕ} (hk : i+k ≤ J) :
    weight r h D J (i+k) * (r^D)^(k*(k-1)) * (r*(r^i*h)^2)^(D*k) =
      weight r h D J i := by
  have h₁ : 2*D*(J-i) = 2*D*(J-(i+k))+2*(D*k) := by
    rw [show J-i=J-(i+k)+k by omega]
    ring
  have h₂ : D*(i+k)^2 = D*i^2 + D*(k*(k-1)) + D*k + i*2*(D*k) := by
    cases k <;> simp
    ring
  rw [weight,weight,inv_mul_eq_div,inv_mul_eq_div,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_pow, mul_pow, mul_pow, ←pow_mul, ←pow_mul, ←pow_mul, ←pow_mul, h₁,h₂]
  simp only [pow_add]
  ring

theorem left_identity {r h : ℝ} (hr : 0 < r) {D J i k : ℕ} (hk : i+k ≤ J) :
    weight r h D J i * (r^D)^(k*(k-1)) * r^(D*k) =
      weight r h D J (i+k) * ((r^(i+k)*h)^2)^(D*k) := by
  have h₁ : 2*D*(J-i) = 2*D*(J-(i+k))+2*(D*k) := by
    rw [show J-i=J-(i+k)+k by omega]
    ring
  have h₂ : D*i^2 + (i+k)*2*(D*k) = D*(i+k)^2 + D*(k*(k-1)) + D*k := by
    cases k <;> simp
    ring
  rw [weight,weight,inv_mul_eq_div,inv_mul_eq_div,
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_pow, mul_pow, ←pow_mul, ←pow_mul, ←pow_mul, ←pow_mul, h₁]
  have he := congrArg (fun l => r^l) h₂
  simp only [pow_add] at he
  rw [pow_add]
  linear_combination -h^(2*D*(J-(i+k))) * h^(2*(D*k)) * he

theorem decay {r h : ℝ} {D J i : ℕ} (hr : 0 < r) (hh : 0 < h)
    (hi : i ≤ J) (hl : i ≠ 0 → (r^i*h)^2 ≤ r)
    (hu : i < J → 1 ≤ r*(r^i*h)^2) :
    ∀ j, j ≤ J →
      weight r h D J j * (r^D)^(gap j i*(gap j i-1)) ≤ weight r h D J i := by
  intro j hj
  rcases lt_trichotomy j i with hji|e|hij
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hji.le
    have hd := hl (by omega)
    rw [gap_left hji.le,show i-j=k by omega]
    apply le_of_mul_le_mul_right _ (show 0 < r^(D*k) by positivity)
    rw [e,left_identity hr (by omega)]
    rw [e] at hd
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hd _)
      (weight_pos hr hh _ _ _).le
  · subst j
    simp [gap]
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hij.le
    have hd := hu (by omega)
    rw [gap_right hij.le,show j-i=k by omega,e]
    refine le_trans (le_mul_of_one_le_right
      (mul_nonneg (weight_pos hr hh _ _ _).le (by positivity))
      (one_le_pow₀ hd (n:=D*k))) ?_
    exact (right_identity hr (by omega)).le

/-- A maximizing index is a nearest logarithmic grid point, clipped
to the two endpoints. Every offset obeys quadratic exponential decay. -/
theorem exists_peak (D J : ℕ) {r h : ℝ} (hD : 0 < D) (hr : 1 < r) (hh : 0 < h) :
    ∃ i, i ≤ J ∧ (i ≠ 0 → (r^i*h)^2 ≤ r) ∧
      (i < J → 1 ≤ r*(r^i*h)^2) ∧
      ∀ j, j ≤ J →
        weight r h D J j * (r^D)^(gap j i*(gap j i-1)) ≤ weight r h D J i := by
  obtain ⟨i,hi,hm⟩ := exists_max_image (range (J+1)) (weight r h D J)
    (nonempty_range_iff.mpr (by omega))
  have hib : i ≤ J := Nat.le_of_lt_succ (mem_range.mp hi)
  have hp : 0 < r := by linarith
  have hl : i ≠ 0 → (r^i*h)^2 ≤ r := by
    intro hiz
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    have he := left_identity (D:=D) (h:=h) hp hib
    simp only [Nat.sub_self,mul_zero,pow_zero,mul_one] at he
    have h₁ := hm j (mem_range.mpr (by omega))
    apply (pow_le_pow_iff_left₀ (sq_nonneg _) hp.le hD.ne').mp
    apply le_of_mul_le_mul_left _ (weight_pos hp hh D J (j+1))
    rw [← he]
    exact mul_le_mul_of_nonneg_right h₁ (by positivity)
  have hu : i < J → 1 ≤ r*(r^i*h)^2 := by
    intro hi'
    have hi'' : i+1 ≤ J := hi'
    have he := right_identity (D:=D) (h:=h) hp hi''
    simp only [Nat.sub_self,mul_zero,pow_zero,mul_one] at he
    have h₁ := hm (i+1) (mem_range.mpr (by omega))
    apply (one_le_pow_iff_of_nonneg (by positivity) hD.ne').mp
    apply le_of_mul_le_mul_left _ (weight_pos hp hh D J (i+1))
    rw [mul_one,he]
    exact h₁
  exact ⟨i,hib,hl,hu,decay hp hh hib hl hu⟩

theorem average_of_ratios {J i : ℕ} {w e : ℕ → ℝ} {A c ε R : ℝ}
    (hi : i ≤ J) (hw : ∀ j, j ≤ J → 0 < w j)
    (ha : 0 ≤ A) (hc : 1 ≤ c) (hε : 0 < ε)
    (hR₁ : 2*c ≤ R) (hR₂ : 8*c^2 ≤ ε * R)
    (he : ∀ j, j ≤ J → e j ≤ A*c^(gap j i))
    (hr : ∀ j, j ≤ J → w j * R^(gap j i*(gap j i-1)) ≤ w i)
    (hl : ∀ j, j ≤ J → 1 ≤ A*c^(gap j i)*e j) :
    |average J w e-1| ≤ A*(c+ε)-1 := by
  apply average_close hi hw ha hc hε hR₁ hR₂ he hr
  intro j hj
  have h := hl j hj
  have hpos : 0 < A*c^(gap j i) := by
    have hnn := mul_nonneg ha (pow_nonneg (by linarith : 0 ≤ c) (gap j i))
    by_contra! hbad
    rw [le_antisymm hbad hnn, zero_mul] at h
    linarith
  apply le_of_mul_le_mul_left _ hpos
  linarith [sq_nonneg (A*c^(gap j i)-1)]

end SignBudget.Bell
