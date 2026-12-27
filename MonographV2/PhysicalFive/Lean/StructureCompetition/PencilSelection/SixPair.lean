module

public import StructureCompetition.PencilSelection.PeakPatterns

/-!
# A six-gate trace for two independent high readouts

PAIR-OBSTRUCTION.md §1. Retain the fifth and sixth products
with their original inputs. Only after reading the specified
outputs do we infer the cap on both of these products.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure SixPair (V : Reg) where
  prefixData : FastFour V
  fifthLeft : ℝ[X]
  fifthRight : ℝ[X]
  sixthLeft : ℝ[X]
  sixthRight : ℝ[X]
  a : fifthLeft ∈ V
  b : fifthRight ∈ V
  c : sixthLeft ∈ augment V (fifthLeft*fifthRight)
  d : sixthRight ∈ augment V (fifthLeft*fifthRight)
  independent : headMinor (fifthLeft*fifthRight) (sixthLeft*sixthRight) ≠ 0
  cap5 : (fifthLeft*fifthRight).natDegree ≤ 24
  cap6 : (sixthLeft*sixthRight).natDegree ≤ 24

variable {V W : Reg} {f g : ℝ[X]}

def SixPair.fifth (A : SixPair V) := A.fifthLeft*A.fifthRight
def SixPair.sixth (A : SixPair V) := A.sixthLeft*A.sixthRight
abbrev SixPair.output (A : SixPair V) := pairSpan V A.fifth A.sixth

theorem pair_trace (h : Program initial 6 W) (hf : f ∈ W) (hg : g ∈ W)
    (hn : headMinor f g ≠ 0) (df : f.natDegree ≤ 24) (dg : g.natDegree ≤ 24) :
    ∃ (V : Reg) (A : SixPair V), W = A.output ∧ W = pairSpan V f g := by
  obtain ⟨U,hu,r,hr,s,hs,rfl⟩ := last_product h
  obtain ⟨V,hv,p,hp,q,hq,rfl⟩ := last_product hu
  have hb : bounded V 16 := program_degree hv
  obtain ⟨hi,he⟩ := pair_change hb hf hg hn
  have hc := pair_upper hb hf hg hn df dg
  have hlarge : ¬ bounded V 9 := by
    intro low
    have h₁ := natDegree_mul_le (p := p) (q := q) |>.trans
      (Nat.add_le_add (low _ hp) (low _ hq))
    have h₂ := (pair_lower hi).1
    omega
  obtain ⟨S⟩ := fast_four hv hlarge
  exact ⟨V,⟨S,p,q,r,s,hp,hq,hr,hs,hi,hc _ (old_mem (new_mem _ _)),hc _ (new_mem _ _)⟩,
    rfl,he⟩

theorem SixPair.high (A : SixPair V) :
    20 ≤ A.fifth.natDegree ∧ 20 ≤ A.sixth.natDegree ∧
      (24 ≤ A.fifth.natDegree ∨ 24 ≤ A.sixth.natDegree) :=
  pair_lower A.independent

theorem SixPair.sums (A : SixPair V) :
    A.fifth.natDegree = A.fifthLeft.natDegree+A.fifthRight.natDegree ∧
    A.sixth.natDegree = A.sixthLeft.natDegree+A.sixthRight.natDegree :=
  ⟨product_natDegree ((by decide : 0 < 20).trans_le A.high.1),
    product_natDegree ((by decide : 0 < 20).trans_le A.high.2.1)⟩

theorem SixPair.fifth_shape (A : SixPair V) :
    (A.fifth.natDegree = 20 ∧ A.prefixData.twenty A.fifthLeft.natDegree A.fifthRight.natDegree) ∨
    (A.fifth.natDegree = 24 ∧ A.prefixData.twentyFour A.fifthLeft.natDegree A.fifthRight.natDegree) :=
  A.prefixData.product A.a A.b A.high.1 A.cap5

theorem SixPair.member (A : SixPair V) {p : ℝ[X]} (h : p ∈ augment V A.fifth) :
    p ∈ V ∨ p.natDegree = A.fifth.natDegree :=
  high_augment A.prefixData.bound ((by decide : 16 < 20).trans_le A.high.1) h

theorem SixPair.not_in_five (A : SixPair V) : A.sixth ∉ augment V A.fifth := by
  intro h
  obtain ⟨p,hp,a,he⟩ := mem_augment.mp h
  have hn : headMinor A.fifth A.sixth ≠ 0 := A.independent
  apply hn
  rw [← he,smul_eq_C_mul,headMinor,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt ((A.prefixData.bound _ hp).trans_lt (by decide : 16 < 24)),
    coeff_eq_zero_of_natDegree_lt ((A.prefixData.bound _ hp).trans_lt (by decide : 16 < 20))]
  ring

theorem SixPair.positive (A : SixPair V) :
    0 < A.sixthLeft.natDegree ∧ 0 < A.sixthRight.natDegree := by
  constructor
  · by_contra! h
    apply A.not_in_five
    rw [SixPair.sixth,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)]
    exact mul_C_mem _ A.d
  by_contra! h
  apply A.not_in_five
  rw [SixPair.sixth,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),mul_comm]
  exact mul_C_mem _ A.c

end
end StructureCompetition.PencilSelection
