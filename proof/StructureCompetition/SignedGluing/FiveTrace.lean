module

public import StructureCompetition.SignedGluing.CommonShift
public import StructureCompetition.PencilSelection.ChartPrefix

/-!
# The two possible last products at degrees twenty-four and eight

FIVE-JOINT.md §1. Start with the entire real program and the two
requested degrees. No restriction on intermediate degrees is assumed.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def FiveReadout (f g : ℝ[X]) : Prop :=
  f.natDegree = 24 ∧ g.natDegree = 8 ∧ ∃ W, Program initial 5 W ∧ f ∈ W ∧ g ∈ W

structure FiveTrace (V : Reg) where
  data : FastFour V
  a : ℝ[X]
  b : ℝ[X]
  left : a ∈ V
  right : b ∈ V
  top : (a*b).natDegree = 24
  eight : data.H.height = 8

abbrev FiveTrace.output {V : Reg} (A : FiveTrace V) := augment V (A.a*A.b)

variable {f g : ℝ[X]} {V : Reg}

theorem FiveReadout.trace (h : FiveReadout f g) :
    ∃ (V : Reg) (A : FiveTrace V), f ∈ A.output ∧ g ∈ V := by
  obtain ⟨df,dg,W,hw,hf,hg⟩ := h
  obtain ⟨V,hv,p,hp,q,hq,rfl⟩ := last_product hw
  have hb : bounded V 16 := program_degree hv
  have hr : 16 < (p*q).natDegree := by
    by_contra! hn
    have := bounded_augment hb hn f hf
    omega
  have hf' := (high_augment hb hr hf).resolve_left (above_bound hb (by omega))
  have me := (high_augment hb hr hg).resolve_right (by omega)
  have hlarge : ¬ bounded V 9 := by
    intro low
    have := natDegree_mul_le (p := p) (q := q) |>.trans
      (Nat.add_le_add (low _ hp) (low _ hq))
    omega
  obtain ⟨A⟩ := fast_four hv hlarge
  have he := A.spectrum me
  have hl := A.L.max
  have ht := A.large
  exact ⟨V,⟨A,p,q,hp,hq,hf'.symm.trans df,by omega⟩,hf,me⟩

theorem FiveTrace.shape (A : FiveTrace V) :
    (A.data.T.height = 12 ∧ A.a.natDegree = 12 ∧ A.b.natDegree = 12) ∨
      (A.data.T.height = 16 ∧ DegreeSplit A.a.natDegree A.b.natDegree 16 8) := by
  have h := A.top
  rcases A.data.product A.left A.right (by omega) h.le with hc|⟨_,hc⟩
  · have := hc.1
    omega
  exact hc

end
end StructureCompetition.SignedGluing
