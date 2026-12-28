module

public import StructureCompetition.PencilSelection.PenaltyIdentity

/-!
# The constant-free offsets of the two true marks

CUBIC-LINE.md §1, equations (2)–(3). Each monic twelve in the
prefix may be stripped of its constant. This changes the product
only by an old readout. Its remaining offset then lies in the
four-dimensional span of the octic, quartic, square and input.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def slots (P : Prefix) : Reg := P.U ⊓ (lcoeff ℝ 0).ker
def stripConstant (f : ℝ[X]) := f-C (f.coeff 0)

variable {P : Prefix} {u v F G : ℝ[X]} {s : ℝ}

theorem slots_mem : u ∈ slots P ↔ u ∈ P.U ∧ u.coeff 0 = 0 := by
  rw [slots,Submodule.mem_inf,LinearMap.mem_ker,lcoeff_apply]

theorem slots_iff : u ∈ slots P ↔ ∃ a b c d : ℝ,
    u = C a*P.H+C b*X^4+C c*X^2+C d*X := by
  rw [slots_mem]
  constructor
  · rintro ⟨hu,h₀⟩
    obtain ⟨A,a,rfl⟩ := operand_decompose P hu
    have hz : (P.operand A).coeff 0 = 0 := by
      norm_num [Prefix.operand,Prefix.H,Prefix.L,quartic,coeff_C_mul,coeff_X_pow,coeff_X]
    rw [coeff_add,hz,zero_add,coeff_C_zero] at h₀
    refine ⟨A.a,A.b,A.c+A.b*P.d,A.d+A.b*P.e,?_⟩
    rw [h₀,map_zero,add_zero,Prefix.operand,Prefix.L,quartic,map_add,map_add,map_mul,map_mul]
    ring
  rintro ⟨a,b,c,d,rfl⟩
  refine ⟨P.U.add_mem (P.U.add_mem (P.U.add_mem (mul_C_mem _ (H_mem _))
    (mul_C_mem _ (early_le_U _ early_X4))) (mul_C_mem _ (early_le_U _ early_X2)))
    (mul_C_mem _ (early_le_U _ early_X)),?_⟩
  norm_num [Prefix.H,coeff_C_mul,coeff_X_pow,coeff_X]

theorem slots_upper (P : Prefix) : slots P ≤ P.U := inf_le_left

theorem slots_offset (hu : u ∈ P.V) (hm : monicTwelve u) :
    stripConstant u-P.T ∈ slots P := by
  rw [slots_mem,stripConstant,sub_right_comm]
  have hc : C (u.coeff 0) ∈ P.U := by
    simpa using mul_C_mem (u.coeff 0) (early_le_U P early_one)
  refine ⟨P.U.sub_mem (monic_offset hu hm) hc,?_⟩
  simp [Prefix.T,Prefix.L,quartic]

theorem constant_old (P : Prefix) (c : ℝ) : C c ∈ P.V := by
  simpa using mul_C_mem c (early_le_V P early_one)

theorem strip_difference (hu : u ∈ P.V) (hv : v ∈ P.V) :
    u*v-stripConstant u*stripConstant v ∈ P.V := by
  convert P.V.sub_mem (P.V.add_mem (mul_C_mem (u.coeff 0) hv)
    (mul_C_mem (v.coeff 0) hu)) (constant_old P (u.coeff 0*v.coeff 0)) using 1
  rw [stripConstant,stripConstant,map_mul]
  ring

theorem mark_offsets (h : mark P F G s) :
    ∃ u ∈ slots P, ∃ v ∈ slots P, F+C s*G-(P.T+u)*(P.T+v) ∈ P.V := by
  obtain ⟨p,hp,q,hq,hm,hn,he⟩ := h
  refine ⟨_,slots_offset hp hm,_,slots_offset hq hn,?_⟩
  rw [add_sub_cancel,add_sub_cancel]
  simpa only [sub_add_sub_cancel] using P.V.add_mem he (strip_difference hp hq)

end
end StructureCompetition.PencilSelection
