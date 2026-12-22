module

public import StructureCompetition.PencilSelection.RecordedColumns

/-!
# Normalize two inputs without changing the register space

SEVEN-FLAG.md §1. Redundant products may be omitted. When
the product adds a direction, both inputs have positive degree,
and their constants can be removed before multiplication.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg} {p q u : ℝ[X]} {a : ℝ}

theorem constant_in (hv : (1:ℝ[X]) ∈ V) (c : ℝ) : C c ∈ V := by
  simpa only [mul_one] using mul_C_mem c hv

theorem positive_operand (hp : p ∈ V) (hq : q ∈ V) (hn : p*q ∉ V) :
    0 < p.natDegree ∧ 0 < q.natDegree := by
  constructor
  · by_contra! he
    apply hn
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he)]
    exact mul_C_mem _ hq
  by_contra! he
  apply hn
  rw [mul_comm,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he)]
  exact mul_C_mem _ hp

theorem clean_factor (hv : (1:ℝ[X]) ∈ V) (hp : p ∈ V) (hd : 0 < p.natDegree) :
    ∃ u, GateInput V u ∧ ∃ a b : ℝ, a ≠ 0 ∧ p=C a*u+C b := by
  let d := p.natDegree
  let f := monicAt d p
  have he : p.coeff d ≠ 0 := by
    have hn : p ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hd; omega
    rw [show d=p.natDegree from rfl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  obtain ⟨hm,hg⟩ := monicAt_degree he le_rfl
  have h₁ : (C (f.coeff 0)).natDegree < f.natDegree := by
    rw [natDegree_C];exact hg.symm ▸ hd
  have hu : GateInput V (f-C (f.coeff 0)) :=
    ⟨V.sub_mem (mul_C_mem _ hp) (constant_in hv _),hm.sub_of_left (degree_lt_degree h₁),
      (natDegree_sub_eq_left_of_natDegree_lt h₁).symm ▸ hd.trans_eq hg.symm,
      by rw [coeff_sub,coeff_C_zero,sub_self]⟩
  refine ⟨_,hu,p.coeff d,p.coeff d*f.coeff 0,he,?_⟩
  have hx : C (p.coeff d)*f = p := by
    unfold f monicAt
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ he,map_one,one_mul]
  rw [mul_sub,hx,map_mul,sub_add_cancel]

theorem augment_scale (V : Reg) (ha : a ≠ 0) (p : ℝ[X]) :
    augment V (C a*p) = augment V p := by
  rw [augment,augment,← smul_eq_C_mul,span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha)]

theorem ordered_gate (hv : (1:ℝ[X]) ∈ V) (hp : p ∈ V) (hq : q ∈ V)
    (hn : p*q ∉ V) :
    ∃ f g, GateInput V f ∧ GateInput V g ∧ g.natDegree ≤ f.natDegree ∧
      f*g ∉ V ∧ augment V (p*q) = augment V (f*g) := by
  obtain ⟨h₁,h₂⟩ := positive_operand hp hq hn
  obtain ⟨f,hf,a,b,ha,he⟩ := clean_factor hv hp h₁
  obtain ⟨g,hg,c,d,hc,hh⟩ := clean_factor hv hq h₂
  have hz : p*q-C (a*c)*(f*g) ∈ V := by
    convert V.add_mem (V.add_mem (mul_C_mem (a*d) hf.mem)
      (mul_C_mem (b*c) hg.mem)) (constant_in hv (b*d)) using 1
    rw [he,hh,map_mul,map_mul,map_mul,map_mul]
    ring
  have eq := (augment_eq hz).trans (augment_scale V (mul_ne_zero ha hc) _)
  have hout : f*g ∉ V := by
    intro h
    exact hn (by simpa only [sub_add_cancel] using V.add_mem hz (mul_C_mem (a*c) h))
  rcases le_total g.natDegree f.natDegree with h|h
  · exact ⟨f,g,hf,hg,h,hout,eq⟩
  exact ⟨g,f,hg,hf,h,by rwa [mul_comm],by rwa [mul_comm g f]⟩

end
end StructureCompetition.PencilSelection
