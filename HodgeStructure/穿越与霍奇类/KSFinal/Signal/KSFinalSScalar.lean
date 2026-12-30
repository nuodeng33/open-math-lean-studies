import KSFinalSResolve

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable [DecidableEq I] [Fintype I]

omit [DecidableEq I] [Fintype I] in
theorem parity {j : I} {s : Finset I} (h : active j s) : s.card%2=0 := by
  rcases h.2 with hh|hh <;> rw [hh]

include hf in
omit [DecidableEq I] [Fintype I] in
theorem symmetric_word {j : I} {s : Finset I} (h : active j s) :
    (adjoint C hc).ρ (F.word s).val=(F.word s).val := by
  rw [F.reverse_word _ hf]
  rcases h.2 with hh|hh <;> norm_num [hh,Family.revSign]

include hf in
theorem opposite_word {j : I} {s : Finset I} (h : active j s) :
    (adjoint C hc).mask ((F.word s).val*F.E j)=0 := by
  let J := adjoint C hc
  rw [J.mask_val,J.reverse,hf,symmetric_word F C hc hf h,← F.shift,
    signs_word F s (parity h) j,ite_eq_left h.1,neg_mul,add_neg_cancel,smul_zero]

omit [DecidableEq I] [Fintype I] in
theorem around (j : I) (s : Finset I) (z : Square ℚ N) (hz : z∈F.Z) :
    z*((F.word s).val*F.E j)=(F.word s).val*F.E j*z := by
  rw [← mul_assoc,central_word F s z hz,mul_assoc,central_letter F j z hz,mul_assoc]

variable (B : TraceFrame F.Z (tr ℚ N) 4)
   (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
include hf hd hn

theorem single_line {j : I} {s : Finset I} (h : active j s)
    (x : Square ℚ N) (hx : F.signs s x) (ha : (adjoint C hc).ρ x=x) :
    ∃ a : ℚ, x=a • (F.word s).val := by
  let J := adjoint C hc
  let u := F.word s
  let z : F.Z := ⟨(u⁻¹).val*x,F.strip s x
    (by rw [show Family.label s=s by simp [Family.label,parity h]];exact hx)⟩
  have heq : (F.word s).val*z.val=x := Units.mul_inv_cancel_left u x
  have hh : J.ρ z.val=z.val := by
    have t := F.center_adj_word J hf s z
    rw [heq,ha,← heq,
      show Family.revSign ℚ s.card=1 by rcases h.2 with he|he <;> norm_num [he,Family.revSign],
      one_smul] at t
    exact (F.word s).isUnit.mul_left_cancel t.symm
  obtain ⟨a,ha'⟩ := F.common_scalar C hc hf (Or.inr hd) hn _ z.property hh
  exact ⟨a,by rw [← heq,← ha',mul_smul_comm,mul_one]⟩

theorem collapse {j : I} {s : Finset I} (h : active j s) (y : Square ℚ N)
    (hy : ∃ z, F.shared j z ∧ y=(F.word s).val*z)
    (hs : (adjoint C hc).mask y=y) (ha : B.average y=y) :
    ∃ a : ℚ, y=a • (F.word s).val := by
  obtain ⟨z,hz,he⟩ := hy
  obtain ⟨b,hb,c,hc',rfl⟩ := (F.shared_iff C hc hf hd hn j z).mp hz
  have ht : y=(adjoint C hc).mask (B.average ((F.word s).val*(b+F.E j*c))) := by
    rw [← he,ha,hs]
  refine ⟨tr ℚ N b / tr ℚ N 1,?_⟩
  rw [ht,mul_add,← mul_assoc,map_add,B.average_left _ _ (central_word F s),
    B.average_left _ _ (around F j s),scalar_average F C hc hf B hd hn b hb,
    scalar_average F C hc hf B hd hn c hc',mul_smul_comm,mul_smul_comm,mul_one,mul_one,
    map_add,map_smul,map_smul,(adjoint C hc).mask_fixed (symmetric_word F C hc hf h),
    opposite_word F C hc hf h,smul_zero,add_zero]

theorem eigen_word {j : I} {s : Finset I} (h : active j s)
    {M : Module.End ℚ (Square ℚ N)} (hm : M∈equivariant F j) :
    ∃ a : ℚ, (reduce F C hc B j*M*reduce F C hc B j) (F.word s).val =
      a • (F.word s).val := by
  let R := reduce F C hc B j
  have hr : R ∈ equivariant F j := background_equivariant F C hc hf j (reduce_mem F C hc B j)
  have hh := (equivariant F j).mul_mem ((equivariant F j).mul_mem hr hm) hr
  exact collapse F C hc hf B hd hn h _
    (residual F j hh s _ (signs_word F s (parity h)) (parity h))
    (reduce_self F C hc hf B hd hn j (M (R (F.word s).val)))
    (reduce_avg F C hc hf B hd hn j (M (R (F.word s).val)))

end Signal
end
end KSFinal
