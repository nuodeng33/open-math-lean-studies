module

public import StructureCompetition.Physical45.FourthRead

/-! All arm coordinates come from one and the same four-gate bank. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Type} [TopologicalSpace D] {n : ℕ} {S : D → Bank n}
  {b : D → ℝ} {p q : D → ℝ[X]}
variable {τ : D → ℝ} {w : D → Eleven} {t : ℝ[X]}
variable {d : D → Thirteen} {z : D → Marks45.Chart} {v : D → ℝ}

lemma PrefixRead.Nwire (h : PrefixRead b S t τ w) (hu : Continuous τ) (hd : Continuous d) :
    Wire b S (fun x => N t (C (τ x)*X) (w x) (d x)) := by
  have r (j : Fin 13) : Continuous (fun x => d x j) := (continuous_apply j).comp hd
  exact h.octic.add (((h.quartic.scale (r 1)).add ((h.input.scale hu).scale (r 3))).add
    ((h.power hu).scale (r 5)))

lemma PrefixRead.Mwire (h : PrefixRead b S t τ w) (hu : Continuous τ) (hd : Continuous d) :
    Wire b S (fun x => M t (C (τ x)*X) (w x) (d x)) := by
  have r (j : Fin 13) : Continuous (fun x => d x j) := (continuous_apply j).comp hd
  exact h.twelve.add ((((h.quartic.scale (r 2)).add ((h.input.scale hu).scale (r 4))).add
    ((h.power hu).scale (r 6))).scale (continuous_const (y := 1/2)))

lemma PrefixRead.oldWire (h : PrefixRead b S t τ w) (hu : Continuous τ) (hd : Continuous d) :
    Wire b S (fun x => readout t (C (τ x)*X) (w x) (d x)) := by
  have r (j : Fin 13) : Continuous (fun x => d x j) := (continuous_apply j).comp hd
  exact (((((h.twelve.scale (r 7)).add (h.octic.scale (r 8))).add
    (h.quartic.scale (r 9))).add (h.scalar (r 10))).add
    ((h.input.scale hu).scale (r 11))).add ((h.power hu).scale (r 12))

lemma PrefixRead.freeWire (h : PrefixRead b S t τ w) (hw : Continuous w) :
    Wire b S (fun x => freePart t (C (τ x)*X) (w x)) :=
  (h.twelve.scale ((continuous_apply 9).comp hw)).add
    (h.octic.scale ((continuous_apply 10).comp hw))

lemma real_split {a : D → ℝ} (hv : Continuous v) (ha : Continuous a)
    (hn : Wire b S p) (hm : Wire b S q) :
    Wire b S (fun x => armLeft (v x) (a x) (p x) (q x)) ∧
    Wire b S (fun x => armRight (v x) (a x) (p x) (q x)) := by
  have hl : Continuous (fun x => armScale (v x) (a x)) := by unfold armScale;fun_prop
  have ne (x : D) : armScale (v x) (a x) ≠ 0 := (zero_lt_one.trans_le (armScale_le _ _)).ne'
  exact ⟨(hn.scale (hl.div_const 2)).add (hm.scale hv),
    hm.add (hn.scale (((continuous_const (y := 2)).mul ha).div hl ne))⟩

end
end StructureCompetition.Physical45.Weights
