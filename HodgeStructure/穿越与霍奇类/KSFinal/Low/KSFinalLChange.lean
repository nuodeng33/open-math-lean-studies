import KSFinalLTable

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


namespace Adapted
variable {F : FamilyData K d} (Q : Adapted F)


theorem blade_expansion (v : Vec8) (a b : Ix) :
    (vecQ d v * actual.χ) a b = ∑ j, v j * (eV d j * actual.χ) a b := by
  change ((∑ j, v j • eV d j) * actual.χ) a b = _
  simp only [Finset.sum_mul,smul_mul_assoc,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem sum_four (q : Pair8 → Fin 8 → Fin 8 → ℚ) :
    (∑ i, ∑ j, ∑ l, q i j l) = ∑ j, ∑ l, ∑ i, q i j l := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  exact fun _ _ => Finset.sum_comm

theorem invariant_pair (hd : d≠0) (x y : Vec8) :
    (∑ i, (Q.w i)⁻¹ * ((∑ j, Q.vec i j * x j) * (∑ k, Q.vec i k * y k))) =
    ∑ j, (nuV d j)⁻¹ * (x j*y j) := by
  have he (i : Pair8) :
      (Q.w i)⁻¹ * ((∑ j, Q.vec i j * x j) * (∑ k, Q.vec i k * y k)) =
      ∑ j, ∑ k, (Q.w i)⁻¹ * (Q.vec i j * Q.vec i k) * (x j*y k) := by
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [he]
  rw [sum_four]
  simp only [← Finset.sum_mul,Q.diagonal hd,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem frame_packet (hd : d ≠0) :
    Q.fixedBlock.pack + Q.moving.pack = ∑ j, covariant (eV d j) (nuV d j) := by
  have ht : Q.fixedBlock.pack + Q.moving.pack =
      ∑ i, covariant (vecQ d (Q.vec i)) (Q.w i) := by
    rw [Fintype.sum_sum_type]
    rfl
  rw [ht]
  funext a b c l
  let readB (i j : Ix) := fun k => (eV d k * actual.χ) i j
  have h₁ := Q.invariant_pair hd (readB a b) (readB c l)
  have h₂ := Q.invariant_pair hd (readB a c) (readB b l)
  have h₃ := Q.invariant_pair hd (readB a l) (readB b c)
  simp only [Finset.sum_apply,covariant,Pi.smul_apply,smul_eq_mul,halfWedge,
    show Actual.χ.val=actual.χ from rfl,blade_expansion,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) h₁ h₂) h₃

theorem full_packet (hd : d≠0) :
    observedQ = covariant (pos d) d + (Q.fixedBlock.pack+Q.moving.pack) := by
  rw [← packet_measured hd,Q.frame_packet hd]
  have hh : packet (system hd) Actual.χ =
      ∑ i, covariant (axes d i) (weight d i) :=
    Finset.sum_congr rfl fun i _ => marked_eq hd i
  rw [hh,Fin.sum_univ_succ]
  simp only [axes,weight,Fin.cons_zero,Fin.cons_succ]

end Adapted

end Low
end
end KSFinal
