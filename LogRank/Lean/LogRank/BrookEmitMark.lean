module

public import LogRank.BrookEmitSupport

/-! The no-contraction term detects exactly the particle count of the selected output letters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {d k n m : ℕ}
    {T : Matrix I (V × J) ℝ} {δ : ℝ}

variable {h : ℕ} {s : Finset I} {Tₕ : Matrix I (V × Tape I h) ℝ} {q : FieldOf I}

theorem part_wordPart (i : I) (x : Tape I h) (hq : Within k q) :
    part i (wordPart x q) = wordPart x (part i q) := by
  induction h generalizing q k with
  | zero => rfl
  | succ h ih =>
    rw [wordPart,ih _ (hq.part _),part_comm i _ hq]
    rfl

theorem vsq_part_word (h : ℕ) (hq : Within k q) (hk : k ≤ d) (i : I) :
    vsq d (fun x : Tape I h => part i (wordPart x q)) ≤
      (k:ℝ)^h * sqMean d (part i q) := by
  simp only [part_wordPart i _ hq]
  exact wordPart_le h ((hq.part i).mono (Nat.sub_le _ _)) hk

theorem wordCross_support (ht : Cost Tₕ 1) (hr : Cost (Exchange.turn Tₕ) (δ^2))
    (hδ : 0 ≤ δ) (hs : RowSupport Tₕ s) (hq : Within k q) (hk : k ≤ d) :
    (∑ v, wordCross d (fun x => stream Tₕ x q v) (fun x => stream Tₕ x q v)) ≤
      (k:ℝ)^h * (sqMean d q + δ * ∑ i ∈ s, sqMean d (part i q)) := by
  rw [wordCross_current d Tₕ hq]
  have hx (x : Tape I h) := (within_wordPart hq x).mono (Nat.sub_le _ _)
  refine (current_support ht hr hδ hs hx hk).trans ?_
  rw [mul_add,mul_left_comm _ δ]
  refine add_le_add (wordPart_le h hq hk) (mul_le_mul_of_nonneg_left ?_ hδ)
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => vsq_part_word h hq hk i

end LogRank.Square.Fast.Brook
