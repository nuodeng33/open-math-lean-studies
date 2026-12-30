import BalanceHull

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}
variable {T : Type*} {a b : T → I}

def stretch (w w₀ : I → ℝ) (d : ℝ) (i : I) := (1+d)*w i - d*w₀ i

variable {w₀ : I → ℝ}

theorem stretchMass (hw : ∑ i, w i = 1) (h0 : ∑ i, w₀ i = 1) (d : ℝ) :
    ∑ i, stretch w w₀ d i = 1 := by
  simp only [stretch,sum_sub_distrib,←mul_sum,hw,h0]
  ring

omit [Fintype I] in
theorem stretchScore (w w₀ s : I → ℝ) (d : ℝ) (S : Finset I) :
    (∑ i ∈ S, stretch w w₀ d i * s i) =
      (1+d)*(∑ i ∈ S, w i*s i)-d*(∑ i ∈ S, w₀ i*s i) := by
  simp only [stretch,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]

theorem canStretch (hm : stable E (fun i => w i*s i)) (h0 : ∑ i, w₀ i*s i = 0) :
    ∃ d : ℝ, 0 < d ∧ stable E (fun i => stretch w w₀ d i*s i) := by
  have h : ∀ᶠ d : ℝ in nhds 0, ∀ S : Finset I, Upper E S → S.Nonempty → S ≠ univ →
      (∑ i ∈ S, stretch w w₀ d i*s i) < 0 := by
    apply Filter.eventually_all.mpr
    intro S
    let f (d : ℝ) := (1+d)*(∑ i ∈ S, w i*s i)-d*(∑ i ∈ S, w₀ i*s i)
    have hf : Continuous f :=
      ((continuous_const.add continuous_id).mul continuous_const).sub
        (continuous_id.mul continuous_const)
    by_cases hS : Upper E S ∧ S.Nonempty ∧ S ≠ univ
    · have hs : f 0 < 0 := by simpa [f] using hm.2 S hS.1 hS.2.1 hS.2.2
      exact ((hf.tendsto 0).eventually_lt_const hs).mono fun d hd _ _ _ => by
        rw [stretchScore]
        exact hd
    · exact Filter.Eventually.of_forall fun _ hu hn hp => (hS ⟨hu,hn,hp⟩).elim
  obtain ⟨d,hd,hh⟩ := h.exists_gt
  exact ⟨d,hd,⟨by rw [stretchScore,hm.1,h0,mul_zero,mul_zero,sub_zero],hh⟩⟩

variable [Fintype T] [DecidableEq I]
omit [Fintype I] in
theorem blend (s : I → ℝ) (a b : T → I) (r r₀ : T → ℝ) (d : ℝ) :
    allocation s a b (fun e => (r e+d*r₀ e)/(1+d)) =
      (1+d)⁻¹ • (allocation s a b r + d • allocation s a b r₀) := by
  simp only [allocation,div_eq_inv_mul,←smul_smul,add_smul,smul_add,sum_add_distrib,smul_sum]

theorem allEdges (hp : bipolar (arc a b) s) (hw : ∑ i, w i = 1)
    (hm : stable (arc a b) (fun i => w i * s i)) :
    ∃ r : T → ℝ, (∀ e, 0 < r e) ∧ (∑ e, r e = 1) ∧ allocation s a b r = w := by
  obtain ⟨r,_,hr,_⟩ := mixture hp hw hm
  have ht : Nonempty T := by
    by_contra! hx
    simp at hr
  let r₀ (_ : T) := (Fintype.card T : ℝ)⁻¹
  have hp' (e : T) : 0 < r₀ e := by unfold r₀; positivity
  have h0 : ∑ e, r₀ e = 1 := by
    simp [r₀]
  obtain ⟨d,hd,hs⟩ := canStretch hm (zero (a:=a) (b:=b) r₀)
  obtain ⟨q,hq,h1,he⟩ := mixture hp (stretchMass hw (mass hp h0) d) hs
  refine ⟨fun e => (q e+d*r₀ e)/(1+d),?_,?_,?_⟩
  · exact fun e => div_pos (add_pos_of_nonneg_of_pos (hq e) (mul_pos hd (hp' e))) (by positivity)
  · rw [←sum_div,sum_add_distrib,←mul_sum,h0,h1,mul_one,div_self (by positivity)]
  · rw [blend,he]
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,stretch,sub_add_cancel]
    exact inv_mul_cancel_left₀ (by positivity) _

end
end JointSlope
