module

public import StructureCompetition.PencilSelection.RationalTrial

/-!
# Rational rows of the recovered basis and readout

PAIR-OBSTRUCTION.md §5. The ten-row inverse has constant
denominators. Both recovered columns have degree at most twelve
for every trial, including trials outside the actual incidence.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {x : TrialSpace} {p q z : TrialSpace → ℝ[X]}

theorem TrialRows.recovered (hp : TrialRows x p) (hq : TrialRows x q) :
    TrialRows x (fun y => recoveredH (p y) (q y)) ∧
    TrialRows x (fun y => recoveredT (p y) (q y)) := by
  have two := TrialScalar.const (x := x) 2
  have hs := (hp 22).div_const 2
  have ht := (hp 21).div_const 2
  have hk := ((hp 19).sub ((two.mul hs).mul ht)).div_const 2
  have hj := (hp 20).sub (hs.pow 2)
  have hu := (hq 18).sub hs
  have hv := (hq 17).sub ht
  have hw := (((hq 15).sub hk).sub (hs.mul hv)).sub (ht.mul hu)
  have ha := (((hp 18).sub (ht.pow 2)).sub (hj.mul (hs.add hu))).div_const 2
  have hb := (((hp 17).sub ((two.mul hs).mul hk)).sub (hj.mul (ht.add hv))).div_const 2
  have hh := ((hk.add hw).add (hs.mul hv)).add (ht.mul hu)
  have hc := ((((hp 15).sub ((two.mul hs).mul hb)).sub ((two.mul ht).mul ha)).sub
    (hj.mul hh)).div_const 2
  have m (n : ℕ) := trial_const x (X^n)
  exact ⟨(((m 8).add ((m 6).scale hu)).add ((m 5).scale hv)).add ((m 3).scale hw),
    ((((((m 12).add ((m 10).scale hs)).add ((m 9).scale ht)).add ((m 7).scale hk)).add
    ((m 6).scale ha)).add ((m 5).scale hb)).add ((m 3).scale hc)⟩

theorem TrialRows.retract (hp : TrialRows x p) (hq : TrialRows x q) (hz : TrialRows x z) :
    TrialRows x (fun y => retraction (p y) (q y) (z y)) := by
  simp only [retraction_apply]
  have h0 : TrialRows x (fun y => C ((z y).coeff 0)) := by
    simpa only [mul_one] using (trial_const x 1).scale (hz 0)
  exact ((((((trial_const x (X^4)).scale (hz 4)).add
    ((trial_const x (X^2)).scale (hz 2))).add
    ((trial_const x X).scale (hz 1))).add h0).add (hp.scale (hz 8))).add (hq.scale (hz 12))

theorem recovered_basis (f g : ℝ[X]) : ReducedBasis (recoveredH f g) (recoveredT f g) := by
  unfold recoveredH recoveredT
  generalize (tenRows f g).decode = d
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [aligned_iff]
    constructor
    · unfold BasisData.octic
      compute_degree
    norm_num [BasisData.octic,coeff_C_mul,coeff_X_pow]
  · norm_num [BasisData.octic,coeff_C_mul,coeff_X_pow]
  · norm_num [cleared,BasisData.octic,coeff_C_mul,coeff_X_pow]
  · rw [aligned_iff]
    constructor
    · unfold BasisData.twelve
      compute_degree
    norm_num [BasisData.twelve,coeff_C_mul,coeff_X_pow]
  · norm_num [BasisData.twelve,coeff_C_mul,coeff_X_pow]
  · norm_num [BasisData.twelve,coeff_C_mul,coeff_X_pow]
  norm_num [cleared,BasisData.twelve,coeff_C_mul,coeff_X_pow]

theorem prefixRetraction_bound (f g v : ℝ[X]) : (prefixRetraction f g v).natDegree ≤ 12 := by
  have h := recovered_basis f g
  have hb : bounded (recoveredSpace f g) 12 :=
    bounded_augment (bounded_augment (bounded_mono (program_degree program_early)
      (by decide)) (h.hdeg.trans (by decide))) h.tdeg
  exact hb _ (retraction_mem _ _ _)

theorem Pivotal.retraction_rule (h : Pivotal (upper x) (lower x)) (v : ℝ[X]) :
    TrialRows x (fun y => trialRetraction (upper y) (lower y) v) := by
  have hz := (trial_const x v).taylor (d := v.natDegree) (fun _ => le_rfl) h.shift_rule
  obtain ⟨hh,ht⟩ := h.first_rule.recovered h.second_rule
  exact (hh.retract ht hz).taylor (d := 12) (fun _ => prefixRetraction_bound ..) h.shift_rule.neg

end
end StructureCompetition.PencilSelection
