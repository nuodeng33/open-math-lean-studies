module

public import StructureCompetition.PencilSelection.ChartMarks

/-!
# Recovering a mark from either of the two high products

PAIR-OBSTRUCTION.md §5. The relation with the specified pair
is determined by rows twenty-four and twenty. Keep these rows
on the actual product to compare its position with the other one.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def HighMark (P : Prefix) (F G p : ℝ[X]) : Prop :=
  ∃ s : ℝ, mark P F G s ∧ p.coeff 20 = p.coeff 24*(F.coeff 20+s)

variable {P : Prefix} {F G p q v : ℝ[X]} {a b : ℝ}

theorem StandardPair.mark_rows (hs : StandardPair F G) (hv : v ∈ P.V)
    (he : v+C a*F+C b*G = p) :
    p.coeff 24 = a ∧ p.coeff 20 = a*F.coeff 20+b := by
  rw [← he]
  simp only [coeff_add,coeff_C_mul,prefix_vanish hv (by decide : 12 < 24),
    prefix_vanish hv (by decide : 12 < 20),hs.topF,hs.topG,
    coeff_eq_zero_of_natDegree_lt (hs.deg2.trans_lt (by decide : 20 < 24)),
    mul_zero,mul_one,add_zero,zero_add,and_self]

theorem StandardPair.high_mark (hs : StandardPair F G) (hv : v ∈ P.V)
    (he : v+C a*F+C b*G = p*q) (hp : p ∈ P.V) (hq : q ∈ P.V) (ha : a ≠ 0) :
    HighMark P F G (p*q) := by
  obtain ⟨h₁,h₂⟩ := hs.mark_rows hv he
  have hd : (p*q).natDegree = 24 :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_mul_le.trans (Nat.add_le_add (bounded_V P _ hp) (bounded_V P _ hq)))
      (h₁.trans_ne ha)
  obtain ⟨u,hu,w,hw,hm,hn,hprod⟩ := high_product_mark hp hq hd
  refine ⟨b/a,⟨u,hu,w,hw,hm,hn,?_⟩,?_⟩
  · rw [hprod,monicAt,h₁,← he,div_eq_mul_inv,map_mul]
    convert P.V.neg_mem (mul_C_mem a⁻¹ hv) using 1
    have hz : C a⁻¹*C a = (1:ℝ[X]) := by rw [← map_mul,inv_mul_cancel₀ ha,map_one]
    linear_combination -F*hz
  rw [h₁,h₂,mul_add,mul_div_cancel₀ _ ha]

theorem StandardPair.low_mark (hs : StandardPair F G) (hv : v ∈ P.V)
    (he : v+C 0*F+C b*G = p*q) (hp : p ∈ P.V) (hq : q ∈ P.V)
    (hn : 20 ≤ (p*q).natDegree) :
    LowMark P G ∧ (p*q).coeff 24 = 0 := by
  obtain ⟨h₁,h₂⟩ := hs.mark_rows hv he
  rw [zero_mul,zero_add] at h₂
  rw [map_zero,zero_mul,add_zero] at he
  have hb : b ≠ 0 := by
    intro h
    rw [h,map_zero,zero_mul,add_zero] at he
    have hx := bounded_V P _ hv
    rw [he] at hx
    omega
  have hd : (p*q).natDegree = 20 := by
    refine le_antisymm ?_ hn
    rw [← he]
    exact (natDegree_add_le ..).trans (max_le ((bounded_V P _ hv).trans (by decide))
      ((natDegree_C_mul_le ..).trans hs.deg2.le))
  refine ⟨low_product_mark hp hq hd ?_,h₁⟩
  rw [monicAt,h₂,← he,mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ hb,map_one,one_mul]
  simpa using P.V.neg_mem (mul_C_mem b⁻¹ hv)

theorem StandardPair.position_cases (hs : StandardPair F G) (hp : p ∈ P.V)
    (hq : q ∈ P.V) (hn : 20 ≤ (p*q).natDegree) (hm : p*q ∈ P.plane F G) :
    HighMark P F G (p*q) ∨ (LowMark P G ∧ (p*q).coeff 24 = 0) := by
  obtain ⟨a,b,v,hv,he⟩ := (mem_plane P).mp hm
  by_cases ha : a = 0
  · subst a
    exact Or.inr (hs.low_mark hv he hp hq hn)
  exact Or.inl (hs.high_mark hv he hp hq ha)

end
end StructureCompetition.PencilSelection
