module

public import LogRank.BrookEmitBase
public import LogRank.BrookPoly

/-! Moving derivatives past the column test and one creation. -/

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

variable {q : FieldOf I}

omit [Fintype V] [Fintype J] in
theorem within_stream (T : Matrix I (V × J) ℝ) (hq : Within k q) (j : J) (v : V) :
    Within (k-1) (stream T j q v) :=
  Within.sum _ fun i _ => (hq.part i).smul _

omit [Fintype V] [Fintype J] in
theorem part_stream (T : Matrix I (V × J) ℝ) (hq : Within k q)
    (i : I) (j : J) (v : V) :
    part i (stream T j q v) = stream T j (part i q) v := by
  rw [stream,part_sum i _ (fun o _ => (hq.part o).smul _),stream]
  exact sum_congr rfl fun o _ => by rw [part_smul i (hq.part o),part_comm i o hq]

theorem within_wordPart (hq : Within k q) (x : Tape I n) :
    Within (k-n) (wordPart x q) := by
  induction n generalizing k q with
  | zero => exact hq
  | succ n ih =>
    rw [wordPart]
    have h := ih (hq.part (x 0)) (Match.tail x)
    rwa [Nat.sub_sub,Nat.add_comm 1] at h

omit [Fintype V] [Fintype J] in
theorem wordPart_stream (T : Matrix I (V × J) ℝ) (hq : Within k q)
    (x : Tape I n) (j : J) (v : V) :
    wordPart x (stream T j q v) = stream T j (wordPart x q) v := by
  induction n generalizing k q with
  | zero => rfl
  | succ n ih =>
    rw [wordPart,part_stream T hq,ih (hq.part _)]
    rfl

theorem part_raiseOne {X : I → FieldOf I} (i : I) (hx : ∀ j, Within k (X j)) :
    part i (raiseOne X) = X i + raiseOne (fun j => part i (X j)) := by
  have h (j : I) := (Within.var j).mul (hx j)
  rw [raiseOne,part_sum i _ (fun j _ => h j)]
  have ht (j : I) := part_mul i (Within.var j) (hx j)
  simp only [ht,part_variableAt,ite_mul,one_mul,zero_mul,
    sum_add_distrib,Fintype.sum_ite_eq]
  rfl

end LogRank.Square.Fast.Brook
