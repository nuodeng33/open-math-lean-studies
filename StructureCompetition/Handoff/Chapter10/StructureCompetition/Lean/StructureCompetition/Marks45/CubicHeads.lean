module

public import StructureCompetition.Marks45.InputHeads

/-!
# The cubic in the reciprocal variable has two distinguished rows

NIL-SECANT-44-CHECK.md §7. The zeroth term is monic centered of
degree twenty. The coefficient of v is monic centered of degree
twenty-four. All higher terms have degree at most sixteen.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {t U : ℝ[X]} {n : ℕ} {f : ℝ[X]}

theorem cap_double (h : f.natDegree ≤ n) : ((2:ℝ[X])*f).natDegree ≤ n := by
  rw [two_mul]
  exact cap_add h h

theorem Inputs.free (h : Inputs t U) (w : Eleven) : (freePart t U w).natDegree ≤ 12 :=
  cap_add (cap_const _ (h.twelve _).cap) (cap_const _ ((h.octic _).cap.trans (by decide)))

theorem Inputs.read (h : Inputs t U) (w : Eleven) (d : Thirteen) :
    (readout t U w d).natDegree ≤ 12 := by
  have ht := h.quartic.cap.trans (by decide : 4 ≤ 12)
  have hu := h.linear.trans (by decide : 1 ≤ 12)
  have hs := (cap_pow 2 h.linear).trans (by decide : 2*1 ≤ 12)
  exact cap_add (cap_add (cap_add (cap_add (cap_add (cap_const _ (h.twelve _).cap)
    (cap_const _ ((h.octic _).cap.trans (by decide)))) (cap_const _ ht))
      (show (C (d 10)).natDegree ≤ 12 by rw [natDegree_C];decide))
      (cap_const _ hu)) (cap_const _ hs)

theorem Inputs.Pzero (h : Inputs t U) (z : Chart) : Head 20 (P₀ t U z) := by
  simp only [P₀]
  rw [add_comm (C _ * _)]
  have hn := h.left z.1 z.2.1
  have hm := h.right z.1 z.2.1
  exact (((hn.mul hm).add
    ((cap_const _ hn.square.cap).trans (by decide))).add
      ((h.read _ _).trans (by decide)))

theorem Inputs.Pone (h : Inputs t U) (z : Chart) : Head 24 (P₁ t U z) := by
  simp only [P₁]
  rw [add_comm _ ((M _ _ _ _)^2)]
  have hn := h.left z.1 z.2.1
  have hm := h.right z.1 z.2.1
  have hu := h.shortN z.2.2.1
  have hw := h.shortM z.2.2.1
  apply Head.add _ ((h.read _ _).trans (by decide))
  apply hm.square.add
  apply cap_add _ ((cap_mul hu hm.cap).trans (by decide))
  apply cap_add _ ((cap_mul hn.cap hw).trans (by decide))
  apply cap_add ((cap_const _ hn.square.cap).trans (by decide))
  rw [mul_assoc 2]
  exact (cap_mul (cap_double (cap_const _ hn.cap)) hu).trans (by decide)

theorem Inputs.Ptwo (h : Inputs t U) (z : Chart) : (P₂ t U z).natDegree ≤ 16 := by
  have hn := (h.left z.1 z.2.1).cap
  have hm := (h.right z.1 z.2.1).cap
  have hu := h.shortN z.2.2.1
  have hw := h.shortM z.2.2.1
  simp only [P₂]
  apply cap_add _ (cap_mul (cap_double hm) hw)
  apply cap_add _ ((cap_mul hu hw).trans (by decide))
  apply cap_add _ ((cap_const _ (cap_pow 2 hu)).trans (by decide))
  rw [mul_assoc 2]
  exact (cap_mul (cap_double (cap_const _ hn)) hu).trans (by decide)

theorem Inputs.Pthree (h : Inputs t U) (z : Chart) : (P₃ t U z).natDegree ≤ 8 :=
  cap_add (cap_const _ (cap_pow 2 (h.shortN _))) (cap_pow 2 (h.shortM _))

end
end StructureCompetition.Marks45
