module

public import StructureCompetition.PencilSelection.ResponseGraph

/-!
# An arithmetic extension of each normalized quotient row

PAIR-OBSTRUCTION.md §5. The triangular monic recurrence unrolls
to a finite polynomial in the upper and lower rows. It agrees
with the Laurent quotient whenever the normalized pair is standard.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

def iterateRows (f g : ℝ[X]) : ℕ → ℕ → ℝ
  | 0,_ => 0
  | d+1,n => f.coeff (revAt 24 n) -
      ∑ i ∈ Finset.range n, iterateRows f g d i*g.coeff (revAt 20 (n-i))

def extendedRatio (f g : ℝ[X]) (n : ℕ) := iterateRows f g (n+1) n

def trialRatio (y : TrialSpace) :=
  extendedRatio (trialFirst (upper y)) (trialSecond (upper y) (lower y))

variable {f g : ℝ[X]} {x : TrialSpace} {p q : TrialSpace → ℝ[X]}

theorem StandardPair.iterate (hs : StandardPair f g) (d n : ℕ) (hn : n < d) :
    iterateRows f g d n = ratioAt f g n := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rw [iterateRows,hs.recur n]
    congr 1
    exact Finset.sum_congr rfl (fun i hi => by
      rw [ih i ((Finset.mem_range.mp hi).trans_le (by omega))])

theorem StandardPair.extended (hs : StandardPair f g) : extendedRatio f g = ratioAt f g :=
  funext fun n => hs.iterate (n+1) n (by omega)

theorem Pivotal.ratio_eq (h : Pivotal (upper x) (lower x)) (hd : InRows (upper x) (lower x)) :
    trialRatio x = ratioAt (trialFirst (upper x)) (trialSecond (upper x) (lower x)) :=
  (h.centered hd).1.extended

theorem TrialRows.iterate (hp : TrialRows x p) (hq : TrialRows x q) (d n : ℕ) :
    TrialScalar x (fun y => iterateRows (p y) (q y) d n) := by
  induction d generalizing n with
  | zero => exact .const 0
  | succ d ih =>
    simp only [iterateRows]
    exact (hp _).sub (trial_sum _ (fun i _ => (ih i).mul (hq _)))

theorem Pivotal.ratio_rule (h : Pivotal (upper x) (lower x)) (n : ℕ) :
    TrialScalar x (fun y => trialRatio y n) := h.first_rule.iterate h.second_rule (n+1) n

theorem GuardedTrial.parameters (h : GuardedTrial x) :
    TrialScalar x (fun y => alphaQ (trialRatio y)) ∧
    TrialScalar x (fun y => betaQ (trialRatio y)) := by
  have hr := h.2.1.ratio_rule
  have h₆ : trialRatio x 6 ≠ 0 := by rw [h.2.1.ratio_eq h.1]; exact (h.2.2 h.1).first
  have h₇ : trialRatio x 7 ≠ 0 := by rw [h.2.1.ratio_eq h.1]; exact (h.2.2 h.1).second
  have hz := ((hr 9).add ((hr 2).mul (hr 7))).add ((hr 3).mul (hr 6))
  have ht := TrialScalar.const (x := x) 2
  exact ⟨(hr 2).sub (hz.div (ht.mul (hr 7)) (mul_ne_zero (by norm_num) h₇)),
    (hr 3).sub (hz.div (ht.mul (hr 6)) (mul_ne_zero (by norm_num) h₆))⟩

end
end StructureCompetition.PencilSelection
