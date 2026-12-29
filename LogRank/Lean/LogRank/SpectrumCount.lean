module

public import LogRank.SpectrumEscape

/-! Count ordered positions. Every tuple above a nonnegative determinant threshold names two genuine sets of coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {M : Matrix X Y ℝ}

abbrev Choice (X Y : Type) (k : ℕ) := (Fin k → Y) × (Fin k → X)

def value (M : Matrix X Y ℝ) (p : Choice X Y k) := |(M.submatrix p.2 p.1).det|

def good (M : Matrix X Y ℝ) (k : ℕ) (L : ℝ) :=
  univ.filter fun p : Choice X Y k => L^k < value M p

theorem energy_eq (M : Matrix X Y ℝ) (k : ℕ) :
    energy M k = ∑ p : Choice X Y k, value M p ^ 2 := by
  simp only [energy,Choice,Fintype.sum_prod_type,value,sq_abs]

theorem total (X Y : Type) [Fintype X] [Fintype Y] (k : ℕ) (L : ℝ) :
    ((areaRoot X Y*L)^k)^2 = (Fintype.card (Choice X Y k):ℝ)*(L^k)^2 := by
  rw [mul_pow,mul_pow]
  congr 1
  rw [← pow_mul,mul_comm k 2,pow_mul,areaRoot,sq_sqrt (by positivity)]
  simp only [Choice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,mul_pow,mul_comm]

omit [Fintype X] [Fintype Y] in
theorem physical {p : Choice X Y k} (h : 0 < value M p) :
    Function.Injective p.1 ∧ Function.Injective p.2 := by
  unfold value at h
  constructor
  · by_contra hn
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,he,hi⟩ := hn
    rw [det_zero_of_column_eq hi (by intro u; simp only [submatrix_apply,he]),abs_zero] at h
    exact lt_irrefl _ h
  by_contra hn
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,he,hi⟩ := hn
  rw [det_zero_of_row_eq hi (by funext u;simp only [submatrix_apply,he]),abs_zero] at h
  exact lt_irrefl _ h

theorem pick (h : ((areaRoot X Y*L)^k)^2 < energy M k) :
    ∃ p : Choice X Y k, L^k < value M p := by
  rw [total,energy_eq] at h
  by_contra! ht
  apply h.not_ge
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun p _ => pow_le_pow_left₀ (abs_nonneg _) (ht p) 2)

theorem High.actual (h : High M r L) (hl : 0 ≤ L) :
    ∃ k : ℕ, 0 < k ∧ k ≤ r ∧
      ∃ (x : Fin k ↪ X) (y : Fin k ↪ Y), L^k < |(M.submatrix x y).det| := by
  obtain ⟨k,hk,hr,he⟩ := h
  obtain ⟨p,hp⟩ := pick he
  have hh := physical ((pow_nonneg hl _).trans_lt hp)
  exact ⟨k,hk,hr,⟨p.2,hh.2⟩,⟨p.1,hh.1⟩,hp⟩

end LogRank.Spectrum
