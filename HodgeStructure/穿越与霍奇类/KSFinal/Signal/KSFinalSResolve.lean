import KSFinalSRecover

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

def resolution : Module.End ℚ (Square ℚ N) :=
  ∑ i, tr ℚ N 1 • (LinearMap.mulRight ℚ (B.b i)*B.average*LinearMap.mulRight ℚ (B.w i))

theorem resolution_val (x : Square ℚ N) :
    resolution F B x = ∑ i, tr ℚ N 1 • (B.average (x*B.w i)*B.b i) := by
  rw [resolution,LinearMap.sum_apply]
  rfl

theorem right_mark (j : I) (b : Square ℚ N) (hb : b∈F.Z) :
    LinearMap.mulRight ℚ b*lineMask (F.E j) (F.ν j) =
      lineMask (F.E j) (F.ν j)*LinearMap.mulRight ℚ b := by
  apply LinearMap.ext
  intro x
  change lineMask (F.E j) (F.ν j) x*b = lineMask (F.E j) (F.ν j) (x*b)
  rw [F.line_conj,F.line_conj,F.τ_mul,(F.mem_Z b).mp hb j,smul_mul_assoc,sub_mul]

variable [DecidableEq I] [Fintype I] (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
include hf hd hn

theorem scalar_average (z : Square ℚ N) (hz : z∈F.Z) :
    B.average z=(tr ℚ N z / tr ℚ N 1) • (1:Square ℚ N) := by
  have ht : tr ℚ N 1 = (32:ℕ) := by rw [← hn]; exact Matrix.trace_one
  exact B.average_scalar Matrix.trace_mul_comm
    (F.nine_center C hc hf hd hn).2.1 (by rw [ht];norm_num) (by norm_num) z hz

theorem resolution_word (s : Finset I) (z : Square ℚ N) (hz : z∈F.Z) :
    resolution F B ((F.word s).val*z)=(F.word s).val*z := by
  let w := (F.word s).val
  have ht : tr ℚ N 1 = (32:ℕ) := by rw [← hn]; exact Matrix.trace_one
  have hv : tr ℚ N 1 ≠ 0 := by rw [ht];norm_num
  rw [resolution_val]
  calc
    _ = ∑ i, w*(tr ℚ N (B.w i*z) • B.b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc _ z (B.w i),B.average_left _ _ (central_word F s),
        scalar_average F C hc hf B hd hn _ (F.Z.mul_mem hz (B.hw i)),
        show tr ℚ N (z*B.w i)=tr ℚ N (B.w i*z) from Matrix.trace_mul_comm _ _,
        mul_smul_comm,mul_one,smul_mul_assoc,smul_smul,mul_div_cancel₀ _ hv,mul_smul_comm]
    _ = _ := by rw [← Finset.mul_sum,B.left _ hz]

theorem resolution_id : resolution F B=1 := by
  have ht : ∀ x, x ∈ LinearMap.ker (resolution F B-1) := by
    apply signs_span F.τ F.τ_involution F.τ_commute
    intro s x hx
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,one_apply_eq_self]
    by_cases he : s.card%2=0
    · have hz := F.strip s x (by rw [show Family.label s=s by simp [Family.label,he]];exact hx)
      have h := resolution_word F C hc hf B hd hn s _ hz
      rw [Units.mul_inv_cancel_left] at h
      exact h
    rw [odd_zero F C hc hf hd hn s x hx he,map_zero]
  exact LinearMap.ext fun x => sub_eq_zero.mp
    (show (resolution F B) x-(1:Module.End ℚ (Square ℚ N)) x=0 from LinearMap.mem_ker.mp (ht x))

/-- The restricted summand is generated on both sides by the small
    self-adjoint summand with the distinguished commutant removed. -/
theorem full_corner (j : I) :
    lineMask (F.E j) (F.ν j) ∈ sandwich (F.zeroReads C hc j) (reduce F C hc B j) := by
  let A := F.zeroReads C hc j
  let T := sandwich A (reduce F C hc B j)
  rw [← one_mul (lineMask _ _),← resolution_id F C hc hf B hd hn,resolution,Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  have hr (z) (hz : z∈F.Z) := (F.left_right C hc j z (F.shared_Z j z hz)).2
  rw [smul_mul_assoc,mul_assoc _ _ (lineMask _ _),right_mark F j _ (B.hw i),← mul_assoc,
    mul_assoc _ B.average (lineMask _ _)]
  exact T.smul_mem _ (carry A _ (hr _ (B.hb i)) (hr _ (B.hw i)) (sandwich_avg F C hc hf B j))

end Signal
end
end KSFinal
