import KSFinalSResidual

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

def reduce (j : I) : Module.End ℚ (Square ℚ N) :=
  B.average * lineMask (F.E j) (F.ν j) * (adjoint C hc).mask

theorem reduce_value (j : I) (x : Square ℚ N) :
    reduce F C hc B j x =
      B.average (lineMask (F.E j) (F.ν j) ((adjoint C hc).mask x)) := rfl

theorem reduce_mem [DecidableEq I] (j : I) :
    reduce F C hc B j ∈ F.zeroReads C hc j :=
  let A := F.zeroReads C hc j
  A.mul_mem (A.mul_mem (F.average_mem C hc j B) (F.line_mem C hc j)) (F.mask_mem C hc j)

theorem central_letter (j : I) (z : Square ℚ N) (hz : z∈F.Z) : z*F.E j=F.E j*z :=
  ((F.τ_fixed j z).mp ((F.mem_Z z).mp hz j)).symm

variable [DecidableEq I] [Fintype I]

omit [DecidableEq I] [Fintype I] in
theorem central_word (s : Finset I) (z : Square ℚ N) (hz : z∈F.Z) :
    z*(F.word s).val=(F.word s).val*z :=
  (F.commute_letters z (fun i => (central_letter F i z hz).symm) s.toList).symm

def active (j : I) (s : Finset I) := j∈s ∧ (s.card=4 ∨ s.card=8)

instance activeDec (j : I) (s : Finset I) : Decidable (active j s) := by
  unfold active;infer_instance

variable (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
include hf hd hn

theorem reduce_sign (j : I) (s : Finset I) (x : Square ℚ N) (hx : F.signs s x) :
    reduce F C hc B j x = if active j s then (adjoint C hc).mask x else 0 := by
  let J := adjoint C hc
  have h := F.signs_mask J hf s x hx
  rw [reduce_value,F.line_sign j s _ h]
  by_cases hj : j∈s
  · rw [ite_eq_left hj]
    by_cases hs : s.card%2=0
    · rw [F.word_average C hc hf hd hn B s _ h (J.mask_image x) hs]
      have hl := Finset.card_le_univ s
      have hp := Finset.card_pos.mpr ⟨j,hj⟩
      have hcases : s.card=2 ∨ s.card=4 ∨ s.card=6 ∨ s.card=8 := by omega
      rcases hcases with h'|h'|h'|h' <;>
        norm_num [active,hj,h',Family.revSign,J]
    · rw [odd_zero F C hc hf hd hn s x hx hs]
      simp
  · rw [ite_eq_right hj,map_zero,ite_eq_right (fun h : active j s => hj h.1)]

theorem reduce_self (j : I) (x : Square ℚ N) :
    (adjoint C hc).mask (reduce F C hc B j x) = reduce F C hc B j x := by
  let R := reduce F C hc B j
  let J := adjoint C hc
  have ht : ∀ y, y∈LinearMap.ker (J.mask*R-R) := by
    apply signs_span F.τ F.τ_involution F.τ_commute
    intro s y hy
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    change J.mask (R y)=R y
    rw [show R y=_ from reduce_sign F C hc hf B hd hn j s y hy]
    split
    · exact J.mask_fixed (J.mask_image y)
    exact map_zero _
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (ht x))

theorem reduce_avg (j : I) (x : Square ℚ N) :
    B.average (reduce F C hc B j x) = reduce F C hc B j x := by
  have ht : tr ℚ N 1 = (32:ℕ) := by rw [← hn]; exact Matrix.trace_one
  have h := B.average_idempotent Matrix.trace_mul_comm
    (F.nine_center C hc hf hd hn).2.1 (by rw [ht];norm_num) (by norm_num)
  exact DFunLike.congr_fun h (lineMask (F.E j) (F.ν j) ((adjoint C hc).mask x))

end Signal
end
end KSFinal
