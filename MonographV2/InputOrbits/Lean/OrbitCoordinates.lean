import OrbitSpaces

/-! Coordinates on the three readout spaces, before any affine change. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000

def takeA (p : ℝ[X]) : Fin 8 → ℝ := ![p.coeff 0,p.coeff 1,p.coeff 2,p.coeff 3,p.coeff 6,p.coeff 8,p.coeff 9,p.coeff 10]

theorem expandA {p : ℝ[X]} (hp : p ∈ spaceA) : p = comb basisA (takeA p) := by
  obtain ⟨d,h1,h2,h3⟩ := (memA p).mp hp
  have eq := p.as_sum_range_C_mul_X_pow' (n := 11) (by omega)
  conv_lhs => rw [eq]
  norm_num [comb,basisA,takeA,H,Fin.sum_univ_succ,Finset.sum_range_succ,h1,h2,h3]
  ring

lemma containsA {V : Reg} (h : ∀ i, basisA i ∈ V) : spaceA ≤ V := by
  intro p hp
  rw [expandA hp]
  exact comb_mem h _

def takeB (p : ℝ[X]) : Fin 8 → ℝ := ![p.coeff 0,p.coeff 1,p.coeff 2,p.coeff 4,p.coeff 6,p.coeff 8,p.coeff 9,p.coeff 10]

theorem expandB {p : ℝ[X]} (hp : p ∈ spaceB) : p = comb basisB (takeB p) := by
  obtain ⟨d,h1,h2,h3⟩ := (memB p).mp hp
  have eq := p.as_sum_range_C_mul_X_pow' (n := 11) (by omega)
  conv_lhs => rw [eq]
  norm_num [comb,basisB,takeB,L,P,Q,Fin.sum_univ_succ,Finset.sum_range_succ,h1,h2,h3]
  ring

lemma containsB {V : Reg} (h : ∀ i, basisB i ∈ V) : spaceB ≤ V := by
  intro p hp
  rw [expandB hp]
  exact comb_mem h _

def takeS (p : ℝ[X]) : Fin 14 → ℝ := ![p.coeff 0,p.coeff 1,p.coeff 2,p.coeff 3,p.coeff 4,p.coeff 5,p.coeff 7,p.coeff 8,p.coeff 10,p.coeff 12,p.coeff 13,p.coeff 14,p.coeff 15,p.coeff 16]

theorem expandS {p : ℝ[X]} (hp : p ∈ spaceS) : p = comb basisS (takeS p) := by
  obtain ⟨d,h1,h2,h3⟩ := (memS p).mp hp
  have eq := p.as_sum_range_C_mul_X_pow' (n := 17) (by omega)
  conv_lhs => rw [eq]
  norm_num [comb,basisS,takeS,expS,Fin.sum_univ_succ,Finset.sum_range_succ,h1,h2,h3]
  ring

lemma containsS {V : Reg} (h : ∀ i, basisS i ∈ V) : spaceS ≤ V := by
  intro p hp
  rw [expandS hp]
  exact comb_mem h _

#print axioms expandA
#print axioms expandB
#print axioms expandS
end
end MF25.FullOrbit
