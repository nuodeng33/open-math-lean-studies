import KSFinalSCoordinates

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

theorem fixed_iff (j : I) (x : Square ℚ N) :
    lineMask (F.E j) (F.ν j) x = x ↔ F.τ j x = -x := by
  rw [F.line_conj]
  constructor
  · intro h
    have ht := congrArg ((2:ℚ) • ·) h
    rw [smul_inv_smul₀ (by norm_num : (2:ℚ)≠0),two_smul,sub_eq_add_neg] at ht
    exact (neg_neg _).symm.trans (congrArg Neg.neg (add_left_cancel ht))
  intro h
  rw [h,sub_neg_eq_add,← two_smul ℚ,inv_smul_smul₀ (by norm_num : (2:ℚ)≠0)]

variable (B : TraceFrame F.Z (tr ℚ N) 4)

variable [DecidableEq I] [Fintype I] (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
include hf hd hn

theorem reduced_product (j : I) (y : Square ℚ N) (hy : F.τ j y = -y)
    (hh : ∀ z∈F.Z, z*y=y*z) (c : ℚ) (hc' : (adjoint C hc).ρ y=c • y)
    (z : Square ℚ N) (hz : z∈F.Z) :
    reduce F C hc B j (y*z) =
      (tr ℚ N z / tr ℚ N 1) • ((2:ℚ)⁻¹ • (y+c • y)) := by
  let J := adjoint C hc
  have hz' : J.ρ z ∈ F.Z := F.reverse_commutes J hf ⟨z,hz⟩
  have hD : lineMask (F.E j) (F.ν j) (y*z)=y*z := by
    rw [fixed_iff,F.τ_mul,(F.mem_Z z).mp hz j,hy,neg_mul]
  have ht : tr ℚ N (J.ρ z)=tr ℚ N z := adjoint_trace C hc _
  rw [reduce_value,line_mask F C hc hf,hD,J.mask_val,J.reverse,hc',mul_smul_comm,
    hh _ hz',map_smul,map_add,map_smul,B.average_left _ _ hh,B.average_left _ _ hh,
    scalar_average F C hc hf B hd hn z hz,scalar_average F C hc hf B hd hn _ hz',
    ht,mul_smul_comm,mul_one,invOf_eq_inv]
  rw [smul_comm c,← smul_add,smul_comm]

theorem entrance_same (j : I) (x z : Square ℚ N) (hz : z∈F.Z) :
    reduce F C hc B j (reduce F C hc B j x*z)=
      (tr ℚ N z / tr ℚ N 1) • reduce F C hc B j x := by
  have hy := (fixed_iff F j _).mp (outer_id F C hc hf B hd hn j x)
  rw [reduced_product F C hc hf B hd hn j _ hy
    (central_value F C hc hf B hd hn j x) 1
    (by rw [value_self F C hc hf B hd hn,one_smul]) z hz,one_smul,
    ← two_smul ℚ,inv_smul_smul₀ (by norm_num : (2:ℚ)≠0)]

theorem entrance_flip (j : I) (x z : Square ℚ N) (hz : z∈F.Z) :
    reduce F C hc B j (F.E j*reduce F C hc B j x*z)=0 := by
  let y := reduce F C hc B j x
  have h₁ : F.τ j y= -y := (fixed_iff F j _).mp (outer_id F C hc hf B hd hn j x)
  have h₂ : F.τ j (F.E j*y)=-(F.E j*y) := by
    rw [F.τ_mul,(F.τ_fixed j _).mpr rfl,h₁,mul_neg]
  have h₃ (u) (hu : u∈F.Z) : u*(F.E j*y)=F.E j*y*u := by
    rw [← mul_assoc,central_letter F j u hu,mul_assoc,
      central_value F C hc hf B hd hn j x u hu,mul_assoc]
  have h₄ : (adjoint C hc).ρ (F.E j*y)=(-1:ℚ) • (F.E j*y) := by
    rw [Adjoint.reverse,hf,value_self F C hc hf B hd hn,neg_one_smul,
      ← F.shift j y,h₁,neg_mul,neg_neg]
  rw [reduced_product F C hc hf B hd hn j _ h₂ h₃ (-1) h₄ z hz,neg_one_smul,
    add_neg_cancel,smul_zero,smul_zero]

end Signal
end
end KSFinal
