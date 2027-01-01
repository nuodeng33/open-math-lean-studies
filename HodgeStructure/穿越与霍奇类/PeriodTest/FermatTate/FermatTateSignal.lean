import FermatTateSign
import Mathlib.Algebra.Order.Ring.Abs

namespace FermatTate
noncomputable section

def Integral (x : ℚ) : Prop := ∃ m : ℤ, x = m

theorem Integral.unit {x : ℚ} (h : Integral x) (e : x ≠ 0) : 1 ≤ |x| := by
  rcases h with ⟨m,rfl⟩
  have hm : m ≠ 0 := by exact_mod_cast e
  have H : 1 ≤ |m| := by rw [le_abs]; omega
  exact_mod_cast H

def Detect (B : ℚ) : Prop :=
  ∃ (n : ℕ) (a f : Fin n → ℚ), (∀ i, |f i| ≤ 1) ∧
    (∑ i, |a i|) ≤ B ∧ Integral (∑ i, a i * f i) ∧ (∑ i, a i * f i) ≠ 0

theorem Detect.unit {B : ℚ} (h : Detect B) : 1 ≤ B := by
  obtain ⟨n,a,f,hf,hb,hi,hn⟩ := h
  refine (hi.unit hn).trans (le_trans ?_ hb)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf i)

def Rows {n : ℕ} (m : Fin n → ℚ) (B cap : ℚ) : Prop :=
  (∑ i, m i) ≤ B ∧ (∀ i, m i ≤ cap) ∧ ∃ v : Fin n → ℚ,
    (∀ i, |v i| ≤ m i) ∧ (∀ i j, Integral (v i-v j)) ∧ ∃ i j, v i ≠ v j

def Paired (n : ℕ) (B cap : ℚ) : Prop :=
  ∃ m : Fin n → ℚ, Rows m B cap ∧ ∀ i, ∃ j, j ≠ i ∧ m j = m i

theorem row_gap {n : ℕ} {m : Fin n → ℚ} {B cap : ℚ} (h : Rows m B cap)
    (i : Fin n) : ∃ j, 1 ≤ m i + m j := by
  obtain ⟨_,_,v,hv,hi,b,c,hbc⟩ := h
  obtain ⟨j,hj⟩ : ∃ j, v i ≠ v j := by
    by_cases e : v i = v b
    · exact ⟨c, ne_of_eq_of_ne e hbc⟩
    · exact ⟨b,e⟩
  exact ⟨j,((hi i j).unit (sub_ne_zero.mpr hj)).trans
    ((abs_sub _ _).trans (add_le_add (hv i) (hv j)))⟩


theorem pair_floor {n : ℕ} (m : Fin n → ℚ) (a : ℚ)
    (ha : ∀ t, a ≤ m t) {j k : Fin n} (hne : j ≠ k) :
    (n : ℚ)*a + (m j - a) + (m k - a) ≤ ∑ i, m i := by
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (s:={j,k})
    (t:=Finset.univ) (f := fun i => m i - a)
    (Finset.subset_univ _) (fun i _ _ => sub_nonneg.mpr (ha i))
  rw [Finset.sum_sub_distrib (s:=Finset.univ)] at hle
  simp [hne] at hle
  linarith

theorem rows_min {n : ℕ} {m : Fin n → ℚ} {B cap : ℚ} (h : Rows m B cap)
    (i : Fin n) : 1 - cap ≤ m i := by
  obtain ⟨j,hj⟩ := row_gap h i
  linarith [h.2.1 j]

theorem paired_bound {n : ℕ} {B cap : ℚ} (h : Paired n B cap) :
    ∃ A : ℚ, 0 ≤ A ∧ 1-cap ≤ A ∧ 2 + ((n:ℚ)-4)*A ≤ B := by
  obtain ⟨m,hm,hbar⟩ := h
  obtain ⟨v,hv,_,i₀,_⟩ := hm.2.2
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ m ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨j,hj⟩ := row_gap hm i
  obtain ⟨k,hk,hjk⟩ := hbar j
  have hf := pair_floor m (m i) (fun t => hi t (Finset.mem_univ _)) hk
  refine ⟨m i,(abs_nonneg _).trans (hv i),rows_min hm i,?_⟩
  linarith [hm.1]

theorem paired_two {n : ℕ} {B cap : ℚ} (h : Paired n B cap)
    (hn : 4 ≤ n) : 2 ≤ B := by
  obtain ⟨A,ha,_,hb⟩ := paired_bound h
  have hq : (4:ℚ) ≤ n := by exact_mod_cast hn
  linarith [mul_nonneg (sub_nonneg.mpr hq) ha]

theorem paired_six {n : ℕ} {B cap : ℚ} (h : Paired n B cap)
    (hn : 6 ≤ n) : 2 + 2*(1-cap) ≤ B := by
  obtain ⟨A,ha,ha',hb⟩ := paired_bound h
  have hq : (6:ℚ) ≤ n := by exact_mod_cast hn
  linarith [mul_nonneg (sub_nonneg.mpr hq) ha]

end
end FermatTate
