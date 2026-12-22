module

public import StructureCompetition.PencilSelection.RationalResidues

/-!
# A finite sign description of the useful trial set

PAIR-OBSTRUCTION.md §5. The degree strip uses a finite list
of coefficient tests on the full window. The guards can use
the polynomial extension of the Laurent rows on that strip.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection

variable {x : TrialSpace} {p q : TrialSpace → ℝ[X]}

theorem TrialRows.degree_test (hp : TrialRows x p) (hc : ∀ y, (p y).natDegree ≤ 64)
    (d : ℕ) : Semi (fun y => (p y).natDegree ≤ d) := by
  have h (i : Fin 65) : Semi (fun y => d < i.val → (p y).coeff i.val = 0) :=
    (Semi.const _).imp (hp i.val).smap.zero
  refine (Semi.all_finite (p := fun i y => d < (i : Fin 65).val → (p y).coeff i.val = 0) h).congr ?_
  intro y
  constructor
  · intro he
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases hm : n < 65
    · exact he ⟨n,hm⟩ hn
    exact coeff_eq_zero_of_natDegree_lt ((hc _).trans_lt (by omega))
  exact fun he i hi => coeff_eq_zero_of_natDegree_lt (he.trans_lt hi)

theorem TrialRows.chi_rule (hp : TrialRows x p) (hq : TrialRows x q) :
    TrialScalar x (fun y => chi (p y) (q y)) := by
  have h (i : ℕ) := TrialScalar.const (x := x) (2/3) |>.mul (hp (revAt 24 i))
  have hc := TrialScalar.const (x := x) (2/3)
  have ht := (hp (revAt 24 5)).sub ((hp (revAt 24 2)).mul (hp (revAt 24 3)))
  have hu := (hq (revAt 20 5)).sub ((hq (revAt 20 2)).mul (hq (revAt 20 3)))
  simp only [chi,quarticCheck,logDrops,logRows,head_coeff,Prod.snd_sub,Prod.fst_sub,
    Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
  exact (hu.sub (hc.mul ht)).add (((hq _).sub (h 2)).mul ((hq _).sub (h 3)))

theorem Pivotal.guards_iff (h : Pivotal (upper x) (lower x)) (hd : InRows (upper x) (lower x)) :
    PairGuards (trialFirst (upper x)) (trialSecond (upper x) (lower x)) ↔
      trialRatio x 6 ≠ 0 ∧ trialRatio x 7 ≠ 0 ∧
      chi (trialFirst (upper x)) (trialSecond (upper x) (lower x)) ≠ 0 ∧ trialDet x ≠ 0 := by
  dsimp only [trialDet]
  rw [h.ratio_eq hd]
  exact ⟨fun hu => ⟨hu.first,hu.second,hu.direct,hu.mixed⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem semi_pivotal : Semi (fun y => Pivotal (upper y) (lower y)) := by
  have hp := genuineRaw.guarded.2.1
  have h₁ := trial_upper (packed genuineRaw.f genuineRaw.g)
  have h₂ := h₁.erase (trial_lower _) hp.1
  exact (h₁ 24).smap.ne_zero.and (h₂ 20).smap.ne_zero

theorem semi_strip : Semi (fun y => InRows (upper y) (lower y)) := by
  have hp := genuineRaw.guarded.2.1
  have h₁ := trial_upper (packed genuineRaw.f genuineRaw.g)
  have h₂ := h₁.erase (trial_lower _) hp.1
  exact (h₁.degree_test (fun y => unpack_cap y.1) 24).and (h₂.degree_test erase_cap 20)

theorem semi_usable : Semi (fun y => Usable (upper y) (lower y)) := by
  have hp := genuineRaw.guarded.2.1
  have hχ := hp.first_rule.chi_rule hp.second_rule
  have hh := (hp.ratio_rule 6).smap.ne_zero.and ((hp.ratio_rule 7).smap.ne_zero.and
    (hχ.smap.ne_zero.and genuineRaw.guarded.det.smap.ne_zero))
  refine (semi_pivotal.and (semi_strip.imp hh)).congr ?_
  intro y
  exact ⟨fun h => ⟨h.1,fun hd => (h.1.guards_iff hd).mpr (h.2 hd)⟩,
    fun h => ⟨h.1,fun hd => (h.1.guards_iff hd).mp (h.2 hd)⟩⟩

end
end StructureCompetition.PencilSelection
