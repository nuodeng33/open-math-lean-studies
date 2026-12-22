module

public import StructureCompetition.PencilSelection.BasisExistence

/-!
# The two leading columns of the square space in a reduced basis

PAIR-OBSTRUCTION.md §4, above (7a). The remainders lie in the
centered cap at degree sixteen. In particular row fifteen vanishes
for every remainder, even when the original residue is zero.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

abbrev squareStrip (H T : ℝ[X]) := pairSpan (alignedRows 4 0) (T*T) (T*H)

variable {H T f g p q : ℝ[X]}

theorem ReducedBasis.low_space (h : ReducedBasis H T) :
    augment early H ≤ alignedRows 2 0 := by
  have he : early ≤ alignedRows 2 0 := aligned_lower (program_degree program_early) (by decide)
  exact augment_le he h.h8

theorem ReducedBasis.cross (h : ReducedBasis H T) (hp : p ∈ augment early H) :
    T*p ∈ squareStrip H T := by
  obtain ⟨a,ha,c,rfl⟩ := mem_augment.mp hp
  have hx : a ∈ alignedRows 1 0 := aligned_one.symm ▸ ha
  have hb := aligned_mul (i := 3) (j := 1) (by decide) (by decide) h.t12 hx
  rw [smul_eq_C_mul,mul_add,mul_left_comm T]
  exact (squareStrip H T).add_mem (old_mem (old_mem hb)) (mul_C_mem _ (new_mem _ _))

theorem ReducedBasis.square (h : ReducedBasis H T) :
    basisSpace H T * basisSpace H T ≤ squareStrip H T := by
  apply Submodule.mul_le.mpr
  intro p hp q hq
  obtain ⟨a,ha,c,rfl⟩ := mem_augment.mp hp
  obtain ⟨b,hb,d,rfl⟩ := mem_augment.mp hq
  have hm := aligned_mul (i := 2) (j := 2) (by decide) (by decide) (h.low_space ha) (h.low_space hb)
  rw [show (a+c • T)*(b+d • T) = a*b+C d*(T*a)+C c*(T*b)+C (c*d)*(T*T) by
    simp only [smul_eq_C_mul,map_mul]; ring]
  let S := squareStrip H T
  exact S.add_mem (S.add_mem (S.add_mem (old_mem (old_mem hm)) (mul_C_mem d (h.cross ha)))
    (mul_C_mem c (h.cross hb))) (mul_C_mem _ (old_mem (new_mem _ _)))

theorem ReducedBasis.hdeg (h : ReducedBasis H T) : H.natDegree ≤ 8 :=
  (aligned_iff.mp h.h8).1

theorem ReducedBasis.tdeg (h : ReducedBasis H T) : T.natDegree ≤ 12 :=
  (aligned_iff.mp h.t12).1

theorem ReducedBasis.columns (h : ReducedBasis H T) (hp : p ∈ squareStrip H T) :
    ∃ b : ℝ, p-C (p.coeff 24)*(T*T)-C b*(T*H) ∈ alignedRows 4 0 := by
  obtain ⟨a,b,u,hu,rfl⟩ := pair_decompose hp
  have hx : (T*T).coeff 24 = 1 := by
    rw [show 24 = 12+12 from rfl,coeff_mul_add_eq_of_natDegree_le h.tdeg h.tdeg,h.top12,one_mul]
  have hy : (T*H).coeff 24 = 0 := coeff_eq_zero_of_natDegree_lt
    ((natDegree_mul_le.trans (Nat.add_le_add h.tdeg h.hdeg)).trans_lt (by decide))
  have hz := coeff_eq_zero_of_natDegree_lt ((aligned_bound 4 0 _ hu).trans_lt (by decide : 4*4 < 24))
  refine ⟨b,?_⟩
  rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,hx,hy,hz,mul_one,mul_zero,zero_add,add_zero]
  convert hu using 1
  ring

theorem ReducedBasis.shape (h : ReducedBasis H T) (hs : StandardPair f g)
    (hf : f ∈ basisSpace H T * basisSpace H T) (hg : g ∈ basisSpace H T * basisSpace H T) :
    ∃ b : ℝ, (f-T*T-C b*(T*H)) ∈ alignedRows 4 0 ∧ (g-T*H) ∈ alignedRows 4 0 := by
  obtain ⟨b,hb⟩ := h.columns (h.square hf)
  obtain ⟨c,hc⟩ := h.columns (h.square hg)
  rw [← hs.deg1,hs.first.coeff_natDegree,map_one,one_mul] at hb
  rw [coeff_eq_zero_of_natDegree_lt (hs.deg2.trans_lt (by decide : 20 < 24)),C_0,
    zero_mul,sub_zero] at hc
  have hx := coeff_eq_zero_of_natDegree_lt ((aligned_bound 4 0 _ hc).trans_lt (by decide : 4*4 < 20))
  have hg' : g.coeff 20 = 1 := hs.deg2 ▸ hs.second.coeff_natDegree
  rw [coeff_sub,hg',coeff_C_mul,show 20 = 12+8 from rfl,
    coeff_mul_add_eq_of_natDegree_le h.tdeg h.hdeg,h.top12,h.top8,one_mul,mul_one] at hx
  rw [(sub_eq_zero.mp hx).symm,map_one,one_mul] at hc
  exact ⟨b,hb,hc⟩

end
end StructureCompetition.PencilSelection
