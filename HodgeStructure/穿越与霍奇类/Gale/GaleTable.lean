import GaleJump

open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace GaleCharge


/-- Real positive representative of the unshifted argument.
The entry stored in a block is shifted by minus a half. -/
def height (z : C) : ℝ := center z + 1 / 2

namespace Block
def total (B : Block) (z : C) :=
  ∑ i, height (row (B.shift i) (B.speed i) z)

theorem total_eq (B : Block) (z : C) : B.total z = B.wave z + B.size / (2:ℝ) := by
  unfold total wave height
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  ring

def positive (B : Block) (z : C) :=
  Finset.univ.filter fun i =>
    center (row (B.shift i) (B.speed i) z) = 1/2 ∧ 0 < B.speed i

def negative (B : Block) (z : C) :=
  Finset.univ.filter fun i =>
    center (row (B.shift i) (B.speed i) z) = 1/2 ∧ 0 < -B.speed i

theorem count_balance (B : Block) (z : C) :
    B.balance z = ((B.positive z).card:ℝ) - (B.negative z).card := by
  unfold balance positive negative jump cut
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  simp

theorem after_cancel (B : Block) (hb : B.simple) (hn : 0 ≤ B.drift) (z : C) :
    (B.positive z).card = (B.negative z).card +
        if center (row B.offset B.drift z) = 1/2 ∧ 0 < B.drift then 1 else 0 := by
  have h := from_ae hb z
  rw [count_balance, jump] at h
  have hn' : ¬ (0 : ℤ) < -B.drift := by omega
  unfold cut at h
  simp only [hn', and_false, ite_false, sub_zero] at h
  split <;> rename_i e
  · rw [ite_eq_left e] at h
    exact_mod_cast (show ((B.positive z).card:ℝ) = (B.negative z).card + 1 by linarith)
  · rw [ite_eq_right e] at h
    exact_mod_cast (show ((B.positive z).card:ℝ) = (B.negative z).card + 0 by linarith)
end Block

variable {I : Type} [Fintype I] (v : I → Vec) (B : I → Block)

def regular (x : C × C) := ∀ i a, center
  (row ((B i).shift a) ((B i).speed a) (line (v i) x)) ≠ 1/2
def reading (x : C × C) : ℝ := ∑ i, (B i).total (line (v i) x)

theorem regular_ae (hn : ∀ i, v i ≠ 0) : ∀ᵐ x ∂μ, regular v B x := by
  unfold regular
  refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
  exact ((row_preserves ((B i).shift a) ((B i).active a)).comp
    (one_measure (hn i))).quasiMeasurePreserving.ae ae_away

theorem reading_eq (n : ℕ) (hc : ∑ i, (B i).size = 2*n+3) (x : C × C) :
    reading v B x = trace v B x + ((n : ℝ) + 3/2) := by
  simp only [reading, Block.total_eq, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Nat.cast_sum, hc, trace]
  push_cast
  ring

theorem cancellation (n : ℕ)
    (hc : ∑ i, (B i).size = 2*n+3)
    (hn : ∀ i, v i ≠ 0) (hd : ∀ i j, i ≠ j → det (v i) (v j) ≠ 0)
    (hs : ∑ i, (B i).drift • v i = 0)
    (ho : ∀ i, 0 ≤ (B i).drift) (he : ∃ i, (B i).drift ≠ 0)
    (ht : ∀ x, regular v B x →
      reading v B x = (n:ℝ)+1 ∨ reading v B x = (n:ℝ)+2) :
    (survivors B).card = 3 ∧ ∀ i z,
      ((B i).positive z).card = ((B i).negative z).card +
        if center (row (B i).offset (B i).drift z) = 1/2 ∧ 0 < (B i).drift
        then 1 else 0 := by
  have hp : ∀ᵐ x ∂μ, (trace v B x)^2 = 1/4 := by
    filter_upwards [regular_ae v B hn] with x hx
    have hr := reading_eq v B n hc x
    rcases ht x hx with hh|hh
    · rw [show trace v B x = -(1/2) by linarith]; norm_num
    · rw [show trace v B x = 1/2 by linarith]; norm_num
  obtain ⟨ha,hb⟩ := three_directions v B hn hd hs he hp
  exact ⟨ha, fun i => (B i).after_cancel (hb i) (ho i)⟩

end GaleCharge
