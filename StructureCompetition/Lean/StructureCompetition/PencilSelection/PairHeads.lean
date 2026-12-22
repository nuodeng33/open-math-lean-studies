module

public import StructureCompetition.PencilSelection.Sequence

/-!
# Two high rows force both actual last gates

PAIR-OBSTRUCTION.md §1. Only the two readouts have a degree cap.
A nonzero determinant on rows 24 and 20 forces a change of basis
between the two outputs and the last two products modulo the prefix.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def headMinor (p q : ℝ[X]) : ℝ :=
  p.coeff 24*q.coeff 20 - p.coeff 20*q.coeff 24

abbrev pairSpan (V : Reg) (p q : ℝ[X]) := augment (augment V p) q

variable {V U : Reg} {p q f g : ℝ[X]}

theorem pair_decompose (h : f ∈ pairSpan V p q) :
    ∃ a b : ℝ, ∃ u ∈ V, f = u+C a*p+C b*q := by
  obtain ⟨v,hv,b,rfl⟩ := mem_augment.mp h
  obtain ⟨u,hu,a,rfl⟩ := mem_augment.mp hv
  exact ⟨a,b,u,hu,by simp only [smul_eq_C_mul]⟩

theorem pair_span_le (h : V ≤ U) (hp : p ∈ U) (hq : q ∈ U) : pairSpan V p q ≤ U :=
  augment_le (augment_le h hp) hq

theorem pair_minor (hv : bounded V 16) {u v : ℝ[X]} (hu : u ∈ V) (hw : v ∈ V)
    (a b c d : ℝ) : headMinor (u+C a*p+C b*q) (v+C c*p+C d*q) =
      (a*d-b*c)*headMinor p q := by
  simp only [headMinor,coeff_add,coeff_C_mul,
    coeff_eq_zero_of_natDegree_lt ((hv _ hu).trans_lt (by decide : 16 < 24)),
    coeff_eq_zero_of_natDegree_lt ((hv _ hu).trans_lt (by decide : 16 < 20)),
    coeff_eq_zero_of_natDegree_lt ((hv _ hw).trans_lt (by decide : 16 < 24)),
    coeff_eq_zero_of_natDegree_lt ((hv _ hw).trans_lt (by decide : 16 < 20))]
  ring

lemma remove_scalar_mem {a : ℝ} (ha : a ≠ 0) (h : C a*p ∈ V) : p ∈ V := by
  simpa only [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul] using
    mul_C_mem a⁻¹ h

theorem pair_change (hv : bounded V 16)
    (hf : f ∈ pairSpan V p q) (hg : g ∈ pairSpan V p q) (hn : headMinor f g ≠ 0) :
    headMinor p q ≠ 0 ∧ pairSpan V p q = pairSpan V f g := by
  have hle := pair_span_le (le_sup_left.trans le_sup_left) hf hg
  obtain ⟨a,b,u,hu,rfl⟩ := pair_decompose hf
  obtain ⟨c,d,v,hw,rfl⟩ := pair_decompose hg
  rw [pair_minor hv hu hw] at hn
  obtain ⟨hδ,hpq⟩ := mul_ne_zero_iff.mp hn
  refine ⟨hpq,le_antisymm ?_ hle⟩
  let S := pairSpan V (u+C a*p+C b*q) (v+C c*p+C d*q)
  have hV : V ≤ S := le_sup_left.trans le_sup_left
  have hx : C a*p+C b*q ∈ S := by
    convert S.sub_mem (show u+C a*p+C b*q ∈ S from old_mem (new_mem _ _)) (hV hu) using 1
    ring
  have hy : C c*p+C d*q ∈ S := by
    convert S.sub_mem (show v+C c*p+C d*q ∈ S from new_mem _ _) (hV hw) using 1
    ring
  refine pair_span_le hV (remove_scalar_mem hδ ?_) (remove_scalar_mem hδ ?_)
  · convert S.sub_mem (mul_C_mem d hx) (mul_C_mem b hy) using 1
    rw [map_sub,map_mul,map_mul]
    ring
  convert S.sub_mem (mul_C_mem a hy) (mul_C_mem c hx) using 1
  rw [map_sub,map_mul,map_mul]
  ring

theorem pair_upper (hv : bounded V 16) (hf : f ∈ pairSpan V p q)
    (hg : g ∈ pairSpan V p q) (hn : headMinor f g ≠ 0)
    (df : f.natDegree ≤ 24) (dg : g.natDegree ≤ 24) :
    bounded (pairSpan V p q) 24 := by
  rw [(pair_change hv hf hg hn).2]
  exact bounded_augment (bounded_augment (bounded_mono hv (by decide)) df) dg

theorem pair_lower (h : headMinor p q ≠ 0) :
    20 ≤ p.natDegree ∧ 20 ≤ q.natDegree ∧ (24 ≤ p.natDegree ∨ 24 ≤ q.natDegree) := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hp
    apply h
    rw [headMinor,coeff_eq_zero_of_natDegree_lt hp,
      coeff_eq_zero_of_natDegree_lt (hp.trans (by decide : 20 < 24)),zero_mul,zero_mul,sub_zero]
  · by_contra! hq
    apply h
    rw [headMinor,coeff_eq_zero_of_natDegree_lt hq,
      coeff_eq_zero_of_natDegree_lt (hq.trans (by decide : 20 < 24)),mul_zero,mul_zero,sub_zero]
  by_contra! hq
  apply h
  rw [headMinor,coeff_eq_zero_of_natDegree_lt hq.1,
    coeff_eq_zero_of_natDegree_lt hq.2,zero_mul,mul_zero,sub_zero]

end
end StructureCompetition.PencilSelection
