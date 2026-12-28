module

public import StructureCompetition.SignedGluing.WeakPoint

/-!
# Equivalence with a genuine product over some standard prefix

FIVE-JOINT.md §1. The octic and the leading readout are normalized
by their own leading coefficients and translated together.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {P : Prefix} {a b f g : ℝ[X]}

theorem product_mark (ha : a ∈ P.V) (hb : b ∈ P.V)
    (hf : f ∈ augment P.V (a*b)) (ht : f.coeff 24 = 1) : MarkValue P f := by
  obtain ⟨u,hu,c,rfl⟩ := mem_augment.mp hf
  rw [smul_eq_C_mul,coeff_add,prefix_vanish hu (by decide),zero_add,coeff_C_mul,
    show 24=12+12 from rfl,coeff_mul_add_eq_of_natDegree_le
      (bounded_V P _ ha) (bounded_V P _ hb)] at ht
  have hn : a.coeff 12*b.coeff 12 ≠ 0 := right_ne_zero_of_mul (ht.trans_ne one_ne_zero)
  obtain ⟨ha',hb'⟩ := mul_ne_zero_iff.mp hn
  refine ⟨_,mul_C_mem _ ha,_,mul_C_mem _ hb,monicAt_degree ha' (bounded_V P _ ha),
    monicAt_degree hb' (bounded_V P _ hb),?_⟩
  have he : c = (a.coeff 12*b.coeff 12)⁻¹ := eq_inv_of_mul_eq_one_left ht
  rw [smul_eq_C_mul,he,mul_inv,map_mul]
  convert hu using 1
  ring

theorem mark_one (h : MarkValue P f) : oneProduct P.V f := by
  obtain ⟨u,hu,v,hv,_,_,hr⟩ := h
  exact ⟨u,hu,v,hv,hr⟩

theorem mark_weak (h : MarkValue P f) (hg : g-P.H ∈ early) : WeakPoint P f g :=
  ⟨h.square,h.monic.1,h.monic.2,hg⟩

theorem mark_readout (h : MarkValue P f) (hg : g-P.H ∈ early) : FiveReadout f g :=
  ⟨h.monic.2,(old_octic hg).1.degree,_,program_extend (program_V P) (mark_one h),
    new_mem _ _,old_mem (U_le_V P (old_octic hg).2)⟩

theorem five_history (ht : f.coeff 24 = 1) (hc : f.coeff 23 = 0) (h₈ : g.coeff 8 = 1)
    (hn : logDrops 24 f ≠ (3:ℝ) • logDrops 8 g) :
    FiveReadout f g ↔ ∃ P : Prefix, MarkValue P f ∧ g-P.H ∈ early := by
  constructor
  · intro h
    obtain ⟨V,A,hf,hg⟩ := h.trace
    rcases A.shape with ⟨hd,_,_⟩|⟨hd,_⟩
    · obtain ⟨P,rfl⟩ := A.data.as_prefix A.eight hd (A.center hf ht hc)
      exact ⟨P,product_mark A.left A.right hf ht,prefix_octic hg h.2.1 h₈⟩
    exact (hn (A.sixteen hd hf hg ht hc h.2.1 h₈)).elim
  rintro ⟨P,h,hg⟩
  exact mark_readout h hg

end
end StructureCompetition.SignedGluing
