module

public import StructureCompetition.SignedGluing.FiveSixteen

/-!
# Excluding the alternative triple at the weak target

FIVE-JOINT.md §1. The fourth gate can only reach twelve near a
weak target with h nonzero. There is no discriminant hypothesis.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

structure WeakPoint (P : Prefix) (f g : ℝ[X]) : Prop where
  square : f ∈ P.V*P.V
  monic : f.Monic
  degree : f.natDegree = 24
  old : g-P.H ∈ early

variable {P : Prefix} {f g : ℝ[X]}

theorem WeakPoint.standard (h : WeakPoint P f g) : StandardPair f (P.T*P.H) :=
  ⟨h.monic,h.degree,(monic_T P).mul (monic_H P),by
    rw [(monic_T P).natDegree_mul (monic_H P),degree_T,degree_H]⟩

theorem WeakPoint.top (h : WeakPoint P f g) : MonicBlock 6 f := by
  have hf : f ∈ alignedRows 6 0 := aligned_square (by decide) (prefix_aligned P) h.square
  exact ⟨hf,h.standard.topF⟩

theorem WeakPoint.oct (h : WeakPoint P f g) : MonicBlock 2 g := (old_octic h.old).1

theorem WeakPoint.head (h : WeakPoint P f g) :
    logDrops 24 f = (2:ℝ) • (logDrops 8 P.H + logDrops 4 P.L) ∧
      logDrops 8 g = logDrops 8 P.H := by
  obtain ⟨hf,_,ht⟩ := weak_drops h.standard h.square
    (mul_mem_mul (T_mem P) (U_le_V P (H_mem P)))
  exact ⟨by rw [hf,ht];module,logDrops_eq (k:=1) (by decide) (by rw [aligned_one];exact h.old)⟩

theorem WeakPoint.obstruction (h : WeakPoint P f g) (hh : P.h ≠ 0) :
    logDrops 24 f ≠ (3:ℝ) • logDrops 8 g := by
  rw [h.head.1,h.head.2,(prefix_drops P).1,(prefix_drops P).2]
  intro he
  simp only [smul_eq_mul,Prod.mk_add_mk,Prod.smul_mk,Prod.mk.injEq] at he
  obtain ⟨hu,hv,hw⟩ := he
  have h₆ : P.h6 = 2*P.d := by linarith only [hu]
  have h₅ : P.h5 = 2*P.e := by linarith only [hv]
  rw [h₆,h₅] at hw
  apply hh
  rw [Prefix.h,Prefix.u,Prefix.v,h₆,h₅]
  linarith only [hw]

end
end StructureCompetition.SignedGluing
