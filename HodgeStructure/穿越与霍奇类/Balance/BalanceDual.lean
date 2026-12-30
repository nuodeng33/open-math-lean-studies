import BalancePotential

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

def bipolar (E : I → I → Prop) (s : I → ℝ) :=
  (∀ i, s i ≠ 0) ∧ ∀ i j, E i j → 0 < s i ∧ s j < 0

def bond (s u : I → ℝ) (i j : I) :=
  (s i * u j - s j * u i)/(s i - s j)

def potential (s u : I → ℝ) (c : ℝ) (i : I) :=
  (u i - c)/s i

omit [Fintype I] in
theorem polarity {i j : I} (hp : 0 < s i) (hn : s j < 0) (c : ℝ) :
    bond s u i j ≤ c ↔ potential s u c i ≤ potential s u c j := by
  have hd := sub_pos.mpr (lt_trans hn hp)
  unfold bond potential
  rw [div_le_iff₀ hd,div_le_iff₀ hp,div_mul_eq_mul_div,le_div_iff_of_neg hn]
  constructor <;> intro h <;> linarith

omit [Fintype I] in
theorem equality {i j : I} (hp : 0 < s i) (hn : s j < 0) (c : ℝ) :
    bond s u i j = c ↔ potential s u c i = potential s u c j := by
  have hd := sub_pos.mpr (lt_trans hn hp)
  unfold bond potential
  rw [div_eq_iff hd.ne', div_eq_div_iff hp.ne' hn.ne]
  constructor <;> intro h <;> linarith

theorem score (hw : ∑ i, w i = 1) (h : ∀ i, s i ≠ 0) (c : ℝ) :
    (∑ i, w i * s i * potential s u c i) = (∑ i, w i * u i) - c := by
  calc
    _ = ∑ i, (w i * u i - w i * c) := by
      apply sum_congr rfl
      intro i _
      unfold potential
      rw [mul_assoc,mul_div_cancel₀ _ (h i),mul_sub]
    _ = _ := by rw [sum_sub_distrib,← sum_mul,hw,one_mul]

theorem below (hp : bipolar E s) (hw : ∑ i, w i = 1)
    (hm : stable E (fun i => w i * s i))
    {c : ℝ} (h : ∀ i j, E i j → bond s u i j ≤ c) : (∑ i, w i * u i) ≤ c := by
  have hr : rising E (potential s u c) :=
    fun i j hij => (polarity (hp.2 i j hij).1 (hp.2 i j hij).2 c).mp (h i j hij)
  have hn := nonpos hm hr
  rw [score hw hp.1] at hn
  exact sub_nonpos.mp hn

theorem exposed (hp : bipolar E s) (hw : ∑ i, w i = 1)
    (hm : stable E (fun i => w i * s i))
    {c : ℝ} (h : ∀ i j, E i j → bond s u i j ≤ c)
    (ht : c ≤ ∑ i, w i * u i) (i j : I) (hij : E i j) : bond s u i j = c := by
  have hr : rising E (potential s u c) :=
    fun i j hij => (polarity (hp.2 i j hij).1 (hp.2 i j hij).2 c).mp (h i j hij)
  exact (equality (hp.2 i j hij).1 (hp.2 i j hij).2 c).mpr
    (rigid hm hr (by rw [score hw hp.1]; exact sub_nonneg.mpr ht) i j)

end
end JointSlope
