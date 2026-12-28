module

public import LogRank.BlockSpecTotal

/-! A one-sided estimate for the weighted sum of high-degree subset products. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset

def spectral {n : ℕ} (a u : Fin n → Fin n → ℝ) : ℝ :=
  (∏ i, ∏ j, a i j) *
    ∑ i, ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => n ≤ 64*S.card),
      ∏ j ∈ S, u i j

theorem spectral_lower {n m : ℕ} (hn : n = 64*m) (hm : 16 ≤ m)
    (a u : Fin n → Fin n → ℝ)
    (h : ∀ i j, (a i j = 1 ∧ u i j = 1/4) ∨
      (0 ≤ a i j ∧ a i j ≤ 3/4 ∧ |u i j| ≤ 1/2)) :
    -(1:ℝ) ≤ 2^(m*m) * spectral a u := by
  have hm' : 1 ≤ m := by omega
  have hh : ∀ i j, allowed (a i j) (u i j) := h
  let A := (2:ℝ)^(m*m) * (∏ i, ∏ j, a i j)
  have hp : 0 ≤ A :=
    mul_nonneg (by positivity) (prod_nonneg fun i _ => prod_nonneg fun j _ => (hh i j).left)
  rw [spectral,← mul_assoc]
  change -(1:ℝ) ≤ A * ∑ i, retained (u i)
  by_cases he : ∃ i, (1/2:ℝ)^m ≤ ∏ j, a i j
  · obtain ⟨i,hi⟩ := he
    exact le_trans (by norm_num : -(1:ℝ) ≤ 0)
      (mul_nonneg hp (zero_le_one.trans (total_large hn hm' hh i hi)))
  have ha (i : Fin n) : (∏ j, a i j) ≤ (1/2:ℝ)^m :=
    le_of_not_ge fun hge => he ⟨i,hge⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (total_lower hn hm' hh) hp)
  rw [mul_neg]
  exact neg_le_neg (weight_small hn hm' hh ha)

theorem spectral_top {n m : ℕ} (hn : n = 64*m) (hm : 16 ≤ m) :
    1 ≤ spectral (n := n) (fun _ _ => 1) (fun _ _ => 1/4) := by
  have hh : ∀ _ _ : Fin n, allowed 1 (1/4) := fun _ _ => Or.inl ⟨rfl,rfl⟩
  have ht : (1/2:ℝ)^m ≤ ∏ _ : Fin n, (1:ℝ) := by
    rw [prod_const_one]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  simp only [spectral,prod_const_one,one_mul]
  exact total_large (a := fun _ _ => 1) (u := fun _ _ => 1/4) hn (by omega)
    hh ⟨0,by omega⟩ ht

end LogRank.BlockLift
