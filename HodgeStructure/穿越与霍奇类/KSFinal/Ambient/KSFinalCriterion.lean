import KSFinalModeList

namespace KSFinal
noncomputable section

open Polynomial
namespace Forms

variable {K I N : Type*} [Field K] [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K] (F : Family K I (Square K N))
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

variable (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hn : Fintype.card N = 32) (hd : Fintype.card I = 9)
include hf hn hd

/-- Exact interpolation conditions on the unknown polynomial. Every
    indicated sign pattern has a nonzero self-adjoint realization. -/
theorem mode_criterion (j : I) (a : K) (p : Polynomial K) :
    solves F C hc j a p ↔ ∀ k b, present k b →
      p.eval (weightEigenvalue a k b) = demand K k b := by
  have h' := fun i => (adjoint_fixed C hc _).mpr (hf i)
  constructor
  · intro h k b hk
    obtain ⟨s,hs,hb⟩ := choose_mode j hd k b hk
    obtain ⟨x,hx,hself,hx'⟩ := F.selfadjoint_signs C hc h' (Or.inr hd) hn s (by
      rw [hs]
      exact fun _ => hk.2.1)
    have hr := response_value F C hc hf hn hd j a s x hx' hself
    have hv := projection_value F C hc hf hn hd j s x hx' hself
    have t := DFunLike.congr_fun (show aeval (readWeight F C hc j a) p *
      (adjoint C hc).mask = (eraseAxis F j).proj (tr K N) from h) x
    rw [mul_apply_eq_comp,(adjoint C hc).mask_fixed hself,
      Module.End.aeval_apply_of_mem_apply_eq_smul hr,hv,hs,hb] at t
    exact smul_left_injective K hx t
  · intro h
    let H := (adjoint C hc).mask
    let P := (eraseAxis F j).proj (tr K N)
    let R := readWeight F C hc j a
    have ht : ∀ x, x ∈ LinearMap.ker (aeval R p * H - P) := by
      apply signs_span F.τ F.τ_involution F.τ_commute
      intro s x hx
      rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,mul_apply_eq_comp]
      by_cases hpar : s.card%2=0
      · have ha : present s.card (decide (j ∈ s)) := by
          have hl := Finset.card_le_univ s
          refine ⟨by omega,hpar,?_⟩
          intro hj
          exact Finset.card_pos.mpr ⟨j,of_decide_eq_true hj⟩
        have hm := F.signs_mask (adjoint C hc) h' s x hx
        have hh := (adjoint C hc).mask_image x
        have hr := response_value F C hc hf hn hd j a s _ hm hh
        have hv := projection_value F C hc hf hn hd j s _ hm hh
        have hp : P*H=P := (eraseAxis F j).proj_mask (adjoint C hc) (fun i => h' i.val)
          (tr K N) Matrix.trace_mul_comm (adjoint_trace C hc)
        change aeval (readWeight F C hc j a) p ((adjoint C hc).mask x) = P x
        rw [Module.End.aeval_apply_of_mem_apply_eq_smul hr,h _ _ ha,← hv]
        exact DFunLike.congr_fun hp x
      · have hz := F.nine_odd (adjoint C hc) h' (F.common_scalar C hc h' (Or.inr hd) hn)
          hd s x hx (by omega)
        rw [hz,map_zero,map_zero,map_zero]
    exact LinearMap.ext fun x => sub_eq_zero.mp
      (show (aeval R p * H) x - P x = 0 from LinearMap.mem_ker.mp (ht x))

end Forms
end
end KSFinal
