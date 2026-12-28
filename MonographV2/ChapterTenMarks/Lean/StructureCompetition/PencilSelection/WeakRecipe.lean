module

public import StructureCompetition.PencilSelection.SeedResidue
public import StructureCompetition.PencilSelection.FiniteCover

/-!
# One marked pair with all prescribed degrees

ONE-DIRECTION.md §1. The first product has two monic degree-twelve
operands over the old space. The lower polynomial is a linear
combination of products. No second product direction is assumed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def weakLower (P : Prefix) (c : ℝ) (a b : ℝ[X]) :=
  (P.T+C c*P.H+a)*P.H+b

def weakUpper (P : Prefix) (u v G : ℝ[X]) (b : ℝ) (w : ℝ[X]) :=
  (P.T+u)*(P.T+v)+C b*G+w

structure WeakRecipe (P : Prefix) (F G : ℝ[X]) : Prop where
  residue : P.h ≠ 0
  lower : ∃ c : ℝ, ∃ a b : ℝ[X], a.natDegree ≤ 6 ∧ b.natDegree ≤ 6 ∧
    G = weakLower P c a b
  upper : ∃ u ∈ P.U, ∃ v ∈ P.U, u.coeff 0 = 0 ∧ v.coeff 0 = 0 ∧
    ∃ s : ℝ, ∃ w ∈ P.V, F = weakUpper P u v G s w

variable {P : Prefix} {F G a b : ℝ[X]} {c : ℝ}

theorem weakLower_eq (P : Prefix) (c : ℝ) (a b : ℝ[X]) :
    weakLower P c a b = P.H^2*(P.L+C c)+P.H*a+b := by
  unfold weakLower Prefix.T
  ring

theorem weakLower_square (hh : P.h ≠ 0) (ha : a.natDegree ≤ 6) (hb : b.natDegree ≤ 6) :
    weakLower P c a b ∈ P.V*P.V := by
  have he := U_le_V P (H_mem P)
  rw [weakLower,add_mul]
  exact (P.V*P.V).add_mem ((P.V*P.V).add_mem
    (mul_mem_mul (P.V.add_mem (T_mem P) (mul_C_mem _ he)) he)
    (square_six_mul P hh ha)) (square_six P hb)

theorem weakLower_degree (P : Prefix) (c : ℝ) (ha : a.natDegree ≤ 6) (hb : b.natDegree ≤ 6) :
    (weakLower P c a b).Monic ∧ (weakLower P c a b).natDegree = 20 := by
  have ht : (C c*P.H+a).natDegree < P.T.natDegree := by
    rw [degree_T]
    exact (natDegree_add_le ..).trans_lt
      (max_lt ((natDegree_C_mul_le ..).trans_lt (by rw [degree_H];decide)) (by omega))
  have hm := ((monic_T P).add_of_left (degree_lt_degree ht)).mul (monic_H P)
  have hd : ((P.T+(C c*P.H+a))*P.H).natDegree = 20 := by
    rw [((monic_T P).add_of_left (degree_lt_degree ht)).natDegree_mul (monic_H P),
      natDegree_add_eq_left_of_natDegree_lt ht,degree_T,degree_H]
  have hl : b.natDegree < ((P.T+(C c*P.H+a))*P.H).natDegree := by omega
  rw [weakLower,add_assoc P.T]
  exact ⟨hm.add_of_left (degree_lt_degree hl),(natDegree_add_eq_left_of_natDegree_lt hl).trans hd⟩

theorem WeakRecipe.second (h : WeakRecipe P F G) :
    G.Monic ∧ G.natDegree = 20 ∧ G ∈ P.V*P.V := by
  obtain ⟨c,a,b,ha,hb,rfl⟩ := h.lower
  obtain ⟨hm,hd⟩ := weakLower_degree P c ha hb
  exact ⟨hm,hd,weakLower_square h.residue ha hb⟩

theorem WeakRecipe.square (h : WeakRecipe P F G) : F ∈ P.V*P.V ∧ G ∈ P.V*P.V := by
  obtain ⟨u,hu,v,hv,_,_,s,w,hw,rfl⟩ := h.upper
  have hg := h.second.2.2
  exact ⟨(P.V*P.V).add_mem ((P.V*P.V).add_mem
    (mul_mem_mul (twelve_input P hu).1 (twelve_input P hv).1)
    (mul_C_mem _ hg)) (V_le_V_square P hw),hg⟩

theorem WeakRecipe.standard (h : WeakRecipe P F G) : StandardPair F G := by
  obtain ⟨u,hu,v,hv,_,_,s,w,hw,rfl⟩ := h.upper
  obtain ⟨hm,hd⟩ := (twelve_input P hu).2
  obtain ⟨hn,he⟩ := (twelve_input P hv).2
  obtain ⟨hg,ht,_⟩ := h.second
  have hx := hm.natDegree_mul hn
  rw [hd,he] at hx
  obtain ⟨h₁,h₂⟩ := shifted_leading (hm.mul hn) hx ht hw s
  exact ⟨h₁,h₂,hg,ht⟩

theorem WeakRecipe.marked (h : WeakRecipe P F G) : ∃ t, mark P F G t := by
  obtain ⟨u,hu,v,hv,_,_,s,w,hw,rfl⟩ := h.upper
  refine ⟨-s,mark_of_offsets P hu hv ?_⟩
  convert hw using 1
  rw [weakUpper,map_neg]
  ring

end
end StructureCompetition.PencilSelection
