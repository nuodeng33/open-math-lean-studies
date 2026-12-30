import KSFinalSFour

namespace KSFinal
noncomputable section
namespace Signal
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


open Criterion

def ad (g : QMat) : Actual.O := Criterion.sandwich g 1 - Criterion.sandwich 1 g

theorem ad_val (g x : QMat) : ad g x=g*x-x*g := by
  rw [ad,LinearMap.sub_apply,sand_val,sand_val,mul_one,one_mul]

theorem slot_left (f : KSFull.C → KSFull.C → ℚ) (g : QMat) (i j : KSFull.C) :
    (∑ x, ∑ y, g x i*(1:QMat) y j*f x y) = ∑ x, g x i*f x j := by
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro y _ h
    rw [Matrix.one_apply_ne h,mul_zero,zero_mul]),Matrix.one_apply_eq,mul_one]

theorem slot_right (f : KSFull.C → KSFull.C → ℚ) (g : QMat) (i j : KSFull.C) :
    (∑ x, ∑ y, (1:QMat) x i*g y j*f x y) = ∑ y, g y j*f i y := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro x _ h
    simp [Matrix.one_apply_ne h]),Matrix.one_apply_eq]
  simp

theorem kernel_ad (g : QMat) (hg : (adjoint χ skew).ρ g= -g) (M : Actual.O)
    (i j k l : KSFull.C) :
    kernel χ (ad g*M-M*ad g) i j k l =
      -act₄ g.transpose (kernel χ M) i j k l := by
  have h1 : (adjoint χ skew).ρ 1 = 1 := by
    rw [adjoint_val,Matrix.transpose_one,mul_one,Units.inv_mul]
  simp only [ad,sub_mul,mul_sub,map_sub,Pi.sub_apply,Layer.post_sand χ skew,Layer.pre_sand χ skew,
    hg,h1]
  rw [slot_left (fun x y => kernel χ M x y k l) (-g) i j,
    slot_right (fun x y => kernel χ M x y k l) g i j,
    slot_right (kernel χ M i j) g k l,slot_left (kernel χ M i j) (-g) k l]
  simp only [act₄,Matrix.transpose_apply,Matrix.neg_apply,neg_mul,Finset.sum_neg_distrib]
  abel

theorem commutator_from_slots (g : QMat) (hg : (adjoint χ skew).ρ g= -g)
    (M : Actual.O) (h : action g.transpose (array₄ (kernel χ M))=0) (x : QMat) :
    M (g*x-x*g)=g*M x-M x*g := by
  have he : ad g*M-M*ad g=0 := by
    apply Layer.ker_inj χ
    rw [map_zero]
    funext i j k l
    have hu := four_entries g.transpose (kernel χ M) ![i,j,k,l]
    rw [h] at hu
    rw [kernel_ad g hg]
    have hx : act₄ g.transpose (kernel χ M) i j k l=0 := hu.symm
    rw [hx,neg_zero]
    rfl
  have ht := DFunLike.congr_fun (sub_eq_zero.mp he) x
  change ad g (M x)=M (ad g x) at ht
  rw [ad_val,ad_val] at ht
  exact ht.symm

variable {I : Type} {K : I → IntermediateField ℚ ℝ}

theorem common_equivariant (F : FamilyData K d) (hd : 0<d) (h : F.all)
    (p : Packet) (hp : Layer.passes F p) : Quartic.read p ∈ equivariant (system hd.ne') 0 := by
  intro i hi k hk hik
  apply commutator_from_slots
  · let G := system hd.ne'
    have hf (r) : (adjoint χ skew).ρ (G.E r)=G.E r :=
      (adjoint_fixed χ skew _).mpr (compatible hd.ne' r)
    rw [Adjoint.reverse,hf,hf,G.anti k i hik.symm]
  · rw [kernel_read χ skew hp.1]
    exact every_pair_axes F hd h p hp i hi k hk hik

end Signal
end
end KSFinal
