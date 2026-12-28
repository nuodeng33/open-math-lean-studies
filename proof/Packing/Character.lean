module

public import Packing.Spectrum

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

open Finset
open scoped BigOperators ComplexConjugate

variable {N u v : ℕ} [NeZero N] {ι : Type} [Fintype ι] {x : ι → ℕ}

def transform (N : ℕ) [NeZero N] (x : ι → ℕ) (t : ZMod N) :=
  𝔼 i, root t ^ (x i)

def square (N : ℕ) [NeZero N] (x : ι → ℕ) : Signal N :=
  fun t => (↑(‖transform N x t‖^2) : ℂ)

lemma square_eq (N : ℕ) [NeZero N] (x : ι → ℕ) :
    square N x = blend (fun i => blend (fun j => tone N (x i) (x j))) := by
  funext t
  exact avg_square _

lemma square_spectrum (N : ℕ) [NeZero N] (small : ∀ i, x i ≤ v) :
    square N x ∈ spectrum N v := by
  rw [square_eq]
  exact spectrum_blend (fun i => spectrum_blend fun j => spectrum_mem (small i) (small j))

lemma average_blend (f : Signal N) (g : ι → Signal N) :
    (𝔼 t, f t * blend g t) = 𝔼 i, 𝔼 t, f t*g i t := by
  simp only [blend,Finset.mul_expect]
  rw [Finset.expect_comm]

lemma average_delta [Nonempty ι] [DecidableEq ι] (c : ℂ) :
    (𝔼 i : ι, 𝔼 j : ι, if i=j then c else 0) = c/(Fintype.card ι:ℂ) := by
  have one (i : ι) : (𝔼 j : ι, if i=j then c else 0) = c/(Fintype.card ι:ℂ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  simp_rw [one]
  exact Fintype.expect_const _

theorem square_mean [Nonempty ι] {f : Signal N} (hf : f ∈ spectrum N u)
    (gap : ∀ i j, i ≠ j → u+x i < x j ∨ u+x j < x i)
    (small : ∀ i, u+x i < N) :
    (𝔼 t, f t * square N x t) = (𝔼 t, f t)/(Fintype.card ι:ℂ) := by
  classical
  rw [square_eq,average_blend]
  have eq (i j : ι) : (𝔼 t, f t * tone N (x i) (x j) t) =
      if i=j then 𝔼 t, f t else 0 := by
    split
    · next hit =>
        subst j
        apply Finset.expect_congr rfl
        intro t _
        simp only [tone,Complex.mul_conj,Complex.normSq_eq_norm_sq,unit_power,one_pow,
          Complex.ofReal_one,mul_one]
    next ne => exact separated hf (gap i j ne) (small i) (small j)
  simp_rw [average_blend,eq]
  exact average_delta _

lemma average_transform [Nonempty ι] (N : ℕ) [NeZero N] (inj : Function.Injective x)
    (small : ∀ i, x i < N) :
    (𝔼 t, ‖transform N x t‖^2) = 1/(Fintype.card ι:ℝ) := by
  have gap : ∀ i j, i ≠ j → 0+x i < x j ∨ 0+x j < x i :=
    fun _ _ ne => by simp only [Nat.zero_add];exact lt_or_gt_of_ne (inj.ne ne)
  have mean := square_mean (spectrum_const 1 N 0) gap (fun i => by simpa using small i)
  apply Complex.ofReal_injective
  rw [avg_real,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  simpa only [one_mul,Fintype.expect_const,square] using mean

end
end MultiplicationBudget.Packing
