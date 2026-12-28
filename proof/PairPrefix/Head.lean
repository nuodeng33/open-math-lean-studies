module

public import ABCCommon.History
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Tactic.FunProp

/-! PAIR-CHARTS. The shared fourth-gate tilt is visible on either monic readout. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

structure Head (n : ℕ) (F : ℝ[X]) : Prop where
  monic : F.Monic
  degree : F.natDegree = n
  center : F.coeff (n-1) = 0

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

lemma Head.top (h : Head n F) : F.coeff n = 1 := by
  have hv := h.monic.coeff_natDegree
  rwa [h.degree] at hv

lemma Head.prev (h : Head n F) (hn : 0 < n) : F.nextCoeff = 0 := by
  rw [nextCoeff_of_natDegree_pos (hn.trans_eq h.degree.symm),h.degree,h.center]

lemma head_of_tilt (hm : F.Monic) (hd : F.natDegree = n) (hn : 0 < n)
    (h : F.nextCoeff = 0) : Head n F := by
  rw [nextCoeff_of_natDegree_pos (hn.trans_eq hd.symm),hd] at h
  exact ⟨hm,hd,h⟩

lemma tilt8 (run : Tower A b H₀) (hg : g ∈ A) (hm : g.Monic) (hd : g.natDegree = 8) :
    g.nextCoeff = 2*b := by
  rw [run.eq] at hg
  exact (high_prev (E₂_cap b) hg (by omega) hm run.monic).trans run.tilt

lemma tilt4 (run : Tower A b H₀) (hg : g ∈ A) (hm : g.Monic) (hd : g.natDegree = 4) :
    g.nextCoeff = b :=
  E₂_prev (run.low hg (by omega)) hm hd

lemma tilt12 (run : Tower A b H₀) (next : Via A 8 4 W) (hg : g ∈ W)
    (hm : g.Monic) (hd : g.natDegree = 12) : g.nextCoeff = 3*b := by
  obtain ⟨x,hx,y,hy,mx,my,dx,dy,rfl⟩ := next
  rw [high_prev run.cap hg (by omega) hm (mx.mul my),mx.nextCoeff_mul my,
    tilt8 run hx mx dx,tilt4 run hy my dy]
  ring

end
end MultiplicationBudget.PairPrefix
