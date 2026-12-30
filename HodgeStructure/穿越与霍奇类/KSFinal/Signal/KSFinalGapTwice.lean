import KSFinalGapKernel

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open Criterion

theorem row_derivative (g : QMat) (hg : (adjoint χ skew).ρ g= -g) (M : Actual.O) :
    kernel χ (Signal.ad g*M)= -Low.row g.transpose (kernel χ M) := by
  have h1 : (adjoint χ skew).ρ 1 = 1 := by
    rw [adjoint_val,Matrix.transpose_one,mul_one,Units.inv_mul]
  funext i j k l
  simp only [Signal.ad,sub_mul,map_sub,Pi.sub_apply,Layer.post_sand χ skew,hg,h1]
  rw [Signal.slot_left (fun x y => kernel χ M x y k l) (-g) i j,
    Signal.slot_right (fun x y => kernel χ M x y k l) g i j]
  simp only [Low.row_val,Pi.neg_apply,Matrix.transpose_apply,Matrix.neg_apply,neg_mul,
    Finset.sum_neg_distrib]
  abel

theorem double_derivative (g : QMat) (hg : (adjoint χ skew).ρ g= -g) (M : Actual.O) :
    kernel χ (Signal.ad g*(Signal.ad g*M))=Low.double g.transpose (kernel χ M) := by
  rw [row_derivative g hg,row_derivative g hg,map_neg,neg_neg]
  rfl

theorem fixed_packet (g : QMat) (hg : (adjoint χ skew).ρ g= -g) (M : Actual.O)
    (ha : Alt (kernel χ M)) (he : Signal.ad g*M=M*Signal.ad g) :
    Low.fixed g.transpose (kernel χ M) := by
  funext i j k l
  have hh := Signal.kernel_ad g hg M i j k l
  rw [he,sub_self,map_zero] at hh
  have ht : Signal.act₄ g.transpose (kernel χ M) i j k l=0 :=
    neg_eq_zero.mp hh.symm
  simp only [Low.rev_val,Low.row_val,Pi.neg_apply]
  have hs₁ u := ha.flip i j u l
  have hs₂ u := ha.flip i j k u
  simp only [hs₁,hs₂]
  exact eq_neg_of_add_eq_zero_right ht

theorem agrees_alt (p : Packet) (hs : Low.symmetric p)
    (hk : ∀ k l, (Low.slab k l p).transpose= -Low.slab k l p) :
    alt p=(8:ℚ) • Low.alternated p := by
  have hs' (i j k l) : p k l i j=p i j k l :=
    congrArg (fun z : Packet => z i j k l) hs
  have h₁ (i j k l) : p j i k l= -p i j k l :=
    congrArg (fun z : QMat => z i j) (hk k l)
  have h₂ (i j k l) : p i j l k= -p i j k l := by
    rw [hs' l k i j,h₁ k l i j,hs' i j k l]
  have h₃ (i j k l) : antisym p i j k l=4*p i j k l := by
    rw [antisym,h₁ i j k l,h₁ i j l k,h₂ i j k l]
    ring
  have h₄ (i j k l) : symPair p i j k l=8*p i j k l := by
    rw [symPair,h₃,h₃,hs' i j k l]
    ring
  funext i j k l
  rw [alt_val,h₄,h₄,h₄]
  simp only [Pi.smul_apply,smul_eq_mul,Low.alt_val]
  ring

end Gap
end
end KSFinal
