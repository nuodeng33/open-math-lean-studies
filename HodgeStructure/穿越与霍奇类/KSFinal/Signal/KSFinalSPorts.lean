import KSFinalSProducts

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (B : TraceFrame F.Z (tr ℚ N) 4)

/-- Two marked signs and four trace-dual coordinates. -/
abbrev Port := Fin 4 ⊕ Fin 4

theorem eight : Fintype.card Port=8 := by decide

def enter (j : I) : Port → Module.End ℚ (Square ℚ N) :=
  Sum.elim
    (fun i => tr ℚ N 1 • (LinearMap.mulRight ℚ (B.b i)*reduce F C hc B j))
    (fun i => tr ℚ N 1 • ((F.ν j)⁻¹ •
      (LinearMap.mulRight ℚ (B.b i)*LinearMap.mulLeft ℚ (F.E j)*reduce F C hc B j)))

def leave (j : I) : Port → Module.End ℚ (Square ℚ N) :=
  Sum.elim
    (fun i => reduce F C hc B j*LinearMap.mulRight ℚ (B.w i))
    (fun i => reduce F C hc B j*LinearMap.mulLeft ℚ (F.E j)*LinearMap.mulRight ℚ (B.w i))

theorem ports_free [DecidableEq I] (j : I) (p : Port) :
    enter F C hc B j p∈F.zeroReads C hc j ∧ leave F C hc B j p∈F.zeroReads C hc j := by
  let A := F.zeroReads C hc j
  have hr := reduce_mem F C hc B j
  have hl := (F.left_right C hc j _ (F.shared_axis j)).1
  have hb (i) := (F.left_right C hc j _ (F.shared_Z j _ (B.hb i))).2
  have hw (i) := (F.left_right C hc j _ (F.shared_Z j _ (B.hw i))).2
  cases p with
  | inl i => exact ⟨A.smul_mem (A.mul_mem (hb i) hr) _,A.mul_mem hr (hw i)⟩
  | inr i => exact ⟨A.smul_mem (A.smul_mem (A.mul_mem (A.mul_mem (hb i) hl) hr) _) _,
      A.mul_mem (A.mul_mem hr hl) (hw i)⟩

variable [DecidableEq I] [Fintype I] (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
include hf hd hn

theorem port_resolution (j : I) :
    (∑ p, enter F C hc B j p*leave F C hc B j p)=lineMask (F.E j) (F.ν j) := by
  let R := reduce F C hc B j
  let D := lineMask (F.E j) (F.ν j)
  let H := LinearMap.mulLeft ℚ (F.E j)
  have hr : R*R=R := idempotent F C hc hf B hd hn j
  have ht : (∑ p, enter F C hc B j p*leave F C hc B j p)=resolution F B*D := by
    rw [Fintype.sum_sum_type,← Finset.sum_add_distrib,resolution,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    let b := LinearMap.mulRight ℚ (B.b i)
    let w := LinearMap.mulRight ℚ (B.w i)
    change (tr ℚ N 1 • (b*R))*(R*w)+(tr ℚ N 1 • ((F.ν j)⁻¹ • (b*H*R)))*(R*H*w)=
      (tr ℚ N 1 • (b*B.average*w))*D
    have hw : w*D=D*w := right_mark F j _ (B.hw i)
    have he : B.average*D=R+(F.ν j)⁻¹ • (H*R*H) := average_split F C hc hf B j
    rw [smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
      mul_assoc _ w D,hw,← mul_assoc _ D w,mul_assoc b B.average D,he,
      mul_add,add_mul,smul_add,mul_smul_comm,smul_mul_assoc]
    simp only [← mul_assoc]
    rw [mul_assoc b R R,mul_assoc (b*H) R R,hr]
  rw [ht,resolution_id F C hc hf B hd hn,one_mul]

end Signal
end
end KSFinal
