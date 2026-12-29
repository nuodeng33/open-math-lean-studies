module

public import LogRank.SpectrumRate

/-! Quantitative frequency of minor witnesses with sampling normalized by all ordered tuples. -/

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

def Plenty (M : Matrix X Y ℝ) (r : ℕ) (L : ℝ) :=
  ∃ k : ℕ, 0 < k ∧ (2*L)^2 < k ∧ k ≤ r ∧
    (Fintype.card (Choice X Y k):ℝ)*((2*L)^(k:ℕ))^2 <
      2*(good M k L).card*(k:ℝ)^k ∧
    ∀ p ∈ good M k L, Function.Injective p.1 ∧ Function.Injective p.2 ∧ L^k < value M p

theorem frequency (hm : ∀ i j, |M i j| ≤ 1) (hl : 0 ≤ L) (h : High M r (2*L)) :
    Plenty M r L := by
  obtain ⟨k,hk,hk',he⟩ := h
  refine ⟨k,hk,size_lower hm hk (by positivity) he,hk',?_,?_⟩
  · have ha : 2*((areaRoot X Y*L)^k)^2 ≤ ((areaRoot X Y * (2*L))^k)^2 := by
      rw [show areaRoot X Y * (2*L) = 2*(areaRoot X Y*L) by ring,mul_pow (2:ℝ) _ k,mul_pow ((2:ℝ)^k) _ 2]
      have ht : (2:ℝ) ≤ ((2:ℝ)^k)^2 := by
        rw [← pow_mul]
        exact le_self_pow₀ (by norm_num) (by omega)
      exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    rw [← total]
    linarith only [he,ha,split_energy hm hk L]
  intro p hp
  have hu : L^k < value M p := (mem_filter.mp hp).2
  have hh := physical ((pow_nonneg hl _).trans_lt hu)
  exact ⟨hh.1,hh.2,hu⟩

end LogRank.Spectrum
