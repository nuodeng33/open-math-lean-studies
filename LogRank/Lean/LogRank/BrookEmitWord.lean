module

public import LogRank.BrookEmitMove
public import LogRank.BrookRotate

/-! The unrestricted word pairing for a derivative tensor is the same rotated current. -/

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

variable {h : ℕ} {Tₕ : Matrix I (V × Tape I h) ℝ} {q : FieldOf I}

theorem vsq_cons (d : ℕ) (X : Tape I (n+1) → FieldOf I) :
    vsq d X = ∑ i, vsq d (fun x => X (Match.cons i x)) :=
  Match.sum_cons _

omit [Fintype V] in
theorem within_emitWord (T : Matrix I (V × Tape I h) ℝ) (hq : Within k q) (v : V) :
    Within (k-1+h) (emitWord T q v) :=
  within_raiseMany fun x => within_stream T hq x v

theorem wordCross_current (d : ℕ) (T : Matrix I (V × Tape I h) ℝ)
    (hq : Within k q) :
    (∑ v, wordCross d (fun x => stream T x q v) (fun x => stream T x q v)) =
      current d T (fun x => wordPart x q) := by
  simp only [wordCross,wordPart_stream T hq,current]
  rw [sum_comm (s := univ) (t := @univ (Tape I h) _),
    sum_comm (s := @univ (Tape I h) _) (t := @univ (Tape I h) _)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem wordCross_load (ht : Cost Tₕ 1) (hr : Cost (Exchange.turn Tₕ) (δ^2))
    (hδ : 0 ≤ δ) (hq : Within k q) (hk : k ≤ d) :
    (∑ v, wordCross d (fun x => stream Tₕ x q v) (fun x => stream Tₕ x q v)) ≤
      (1+(k:ℝ)*δ) * vsq d (fun x : Tape I h => wordPart x q) := by
  rw [wordCross_current d Tₕ hq]
  exact current_le ht hr hδ
    (fun x => (within_wordPart hq x).mono (Nat.sub_le _ _)) hk

end LogRank.Square.Fast.Brook
