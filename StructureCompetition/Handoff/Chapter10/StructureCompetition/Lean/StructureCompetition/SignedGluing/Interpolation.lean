module

public import StructureCompetition.SignedGluing.UniformComparison

/-!
# A common pair of readouts from two marked values

SIGNED-GLUING.md (4). Use the prescribed separation. The computed
twenty has a degree cap even if its leading coefficient vanishes.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def recoverG (s t : ℝ) (p q : ℝ[X]) := C (t-s)⁻¹*(q-p)
def recoverF (s t : ℝ) (p q : ℝ[X]) := p-C s*recoverG s t p q

variable {P : Prefix} {f g p q : ℝ[X]} {s t : ℝ}

theorem recover_pair (h : s ≠ t) (f g : ℝ[X]) :
    recoverF s t (f+C s*g) (f+C t*g) = f ∧ recoverG s t (f+C s*g) (f+C t*g) = g := by
  have he : recoverG s t (f+C s*g) (f+C t*g) = g := by
    rw [recoverG,show f+C t*g-(f+C s*g) = C (t-s)*g by rw [map_sub];ring,
      ← mul_assoc,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr h.symm),map_one,one_mul]
  exact ⟨by rw [recoverF,he,add_sub_cancel_right],he⟩

theorem recover_values (h : s ≠ t) (p q : ℝ[X]) :
    recoverF s t p q+C s*recoverG s t p q = p ∧ recoverF s t p q+C t*recoverG s t p q = q := by
  have hm : C (t-s)*recoverG s t p q = q-p := by
    rw [recoverG,← mul_assoc,← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr h.symm),map_one,one_mul]
  rw [map_sub] at hm
  rw [recoverF,sub_add_cancel]
  exact ⟨rfl,by linear_combination hm⟩

theorem recover_marks (h : s ≠ t) (hp : MarkValue P p) (hq : MarkValue P q) :
    separated P (recoverF s t p q) (recoverG s t p q) 0 := by
  refine ⟨s,t,h,abs_pos.mpr (sub_ne_zero.mpr h),?_,?_⟩
  · change MarkValue P (recoverF s t p q+C s*recoverG s t p q)
    rwa [(recover_values h p q).1]
  change MarkValue P (recoverF s t p q+C t*recoverG s t p q)
  rwa [(recover_values h p q).2]

theorem recovered_degrees (s t : ℝ) (hp : MarkValue P p) (hq : MarkValue P q) :
    (recoverF s t p q).Monic ∧ (recoverF s t p q).natDegree = 24 ∧
      (recoverG s t p q).natDegree ≤ 20 := by
  have hg : (recoverG s t p q).natDegree ≤ 20 := (natDegree_C_mul_le ..).trans (hp.drop hq)
  have hd : (C s*recoverG s t p q).natDegree < p.natDegree :=
    ((natDegree_C_mul_le ..).trans hg).trans_lt (by rw [hp.monic.2];decide)
  exact ⟨hp.monic.1.sub_of_left (degree_lt_degree hd),
    (natDegree_sub_eq_left_of_natDegree_lt hd).trans hp.monic.2,hg⟩

theorem recover_joint (h : s ≠ t) (hp : MarkValue P p) (hq : MarkValue P q) :
    Joint24 (recoverF s t p q) (recoverG s t p q) := by
  obtain ⟨_,hf,hg⟩ := recovered_degrees s t hp hq
  exact ⟨hf.le,hg.trans (by decide),_,compose_program (program_V P)
    (program_separated P (recover_marks h hp hq)),plane_left P _ _,plane_right P _ _⟩

end
end StructureCompetition.SignedGluing
