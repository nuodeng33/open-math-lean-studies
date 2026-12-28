module

public import StructureCompetition.SignedGluing.TranslatedRoot

/-!
# Normalizing an arbitrary signed five-gate readout

SIGNED-GLUING.md §§1–2. The same input translation is applied to
the two normalized readouts. The sign test survives this operation.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def trialOctic (f g : ℝ[X]) := taylor (trialShift f) (monicAt 8 g)

def trialPrefix (f g : ℝ[X]) := solvePrefix (trialFirst f) (trialOctic f g)

variable {P : Prefix} {f g : ℝ[X]}

theorem WeakPoint.normal (h : WeakPoint P f g) :
    trialFirst f = f ∧ trialOctic f g = g := by
  have ht := h.standard.topF
  have hz := square_centered h.square
  have hg : g.coeff 8 = 1 := h.oct.2
  simp [trialFirst,trialOctic,trialShift,centerShift,monicAt,ht,hz,hg]

theorem WeakPoint.trial (h : WeakPoint P f g) (hh : P.h ≠ 0) : trialPrefix f g = P := by
  rw [trialPrefix,h.normal.1,h.normal.2,h.recovered hh]

theorem FiveReadout.pivots (h : FiveReadout f g) : f.coeff 24 ≠ 0 ∧ g.coeff 8 ≠ 0 := by
  have hf := h.1
  have hg := h.2.1
  rw [← hf,← hg,coeff_natDegree,coeff_natDegree]
  exact ⟨leadingCoeff_ne_zero.mpr (by rintro rfl;simp at hf),
    leadingCoeff_ne_zero.mpr (by rintro rfl;simp at hg)⟩

theorem FiveReadout.normal (h : FiveReadout f g) :
    FiveReadout (trialFirst f) (trialOctic f g) ∧
    (trialFirst f).coeff 24 = 1 ∧ (trialFirst f).coeff 23 = 0 ∧
    (trialOctic f g).coeff 8 = 1 ∧
    doubleResidue (trialOctic f g) = testResidue g := by
  obtain ⟨hm,hd⟩ := monicAt_degree h.pivots.1 h.1.le
  obtain ⟨hm',hd'⟩ := monicAt_degree h.pivots.2 h.2.1.le
  have hs : StandardPair (monicAt 24 f) (X^20) :=
    ⟨hm,hd,monic_X_pow 20,natDegree_X_pow _⟩
  have hz := (hs.translate (trialShift f)).topF
  have h₈ : (trialOctic f g).coeff 8 = 1 :=
    hd' ▸ (coeff_taylor_natDegree (trialShift f) _).trans hm'
  refine ⟨?_,hz,hs.centered,h₈,translated_root hd'.le (monicAt_coeff h.pivots.2) _⟩
  obtain ⟨V,hv,hf,hg⟩ := h.2.2
  exact ⟨(natDegree_taylor _ _).trans hd,(natDegree_taylor _ _).trans hd',_,
    hv.translate (trialShift f),Submodule.mem_map.mpr ⟨_,mul_C_mem _ hf,rfl⟩,
    Submodule.mem_map.mpr ⟨_,mul_C_mem _ hg,rfl⟩⟩

end
end StructureCompetition.SignedGluing
