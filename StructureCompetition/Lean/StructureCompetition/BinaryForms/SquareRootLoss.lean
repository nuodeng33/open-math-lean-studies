module

public import StructureCompetition.BinaryForms.LossBound

/-! The inactive-direction liminf in the extended reals, including sequences whose ratio goes to infinity. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]}

theorem varies_of_critical (hd : 0<d) (hp : Form d P)
    (hc : (critical d P).ncard=d) : Nonconstant d P := by
  by_contra hn
  have he : traceForm d P=fun _ => traceForm d P 0 :=
    funext (fun t => by_contra (fun hv => hn ⟨t,0,hv⟩))
  have hh : critical d P=period := by
    ext t
    refine ⟨fun ht => ht.1,fun ht => ⟨ht,?_⟩⟩
    have hm := trace_derivative hp t
    rw [he] at hm
    exact hm.unique (hasDerivAt_const _ _)
  rw [hh,period,(Set.Ioc_infinite (by linarith only [pi_pos] : -(π/2)<π/2)).ncard] at hc
  exact hd.ne hc

theorem Balanced.loss_bound (hb : Balanced d P) (hd : 16≤d)
    (hc : (critical d P).ncard=d) (hn : ¬Harmonic d P) :
    (1-2*(lostDirections d P/Real.sqrt d)^2)*log d≤16 := by
  obtain ⟨hp,hu,_⟩ := supporting_iff.mpr hb
  obtain ⟨b,S,h⟩ := make_frame hp hu (varies_of_critical (by omega) hp hc) hc
  exact h.loss_bound hd hb hn

theorem liminf_real_lower {ι : Type*} {l : Filter ι} {u : ι → ℝ} {c : ℝ}
    (he : ∀ b : ℝ, b<c → ∀ᶠ n in l, b≤u n) :
    (c : EReal)≤liminf (fun n => (u n : EReal)) l := by
  by_contra! h
  obtain ⟨b,hb,hh⟩ := EReal.exists_between_coe_real h
  exact hb.not_ge (le_liminf_of_le (h := (he b (EReal.coe_lt_coe_iff.mp hh)).mono
    (fun _ hx => EReal.coe_le_coe_iff.mpr hx)))

theorem sqrt_loss_limit {ι : Type*} {l : Filter ι} {D : ι → ℕ} {u : ι → ℝ}
    (hd : Tendsto D l atTop) (hu : ∀ n, 0≤u n)
    (he : ∀ᶠ n in l, (1-2*(u n)^2)*log (D n)≤16) :
    ((1/Real.sqrt 2 : ℝ) : EReal)≤liminf (fun n => (u n : EReal)) l := by
  apply liminf_real_lower
  intro b hb
  by_cases hh : b≤0
  · exact Eventually.of_forall (fun n => hh.trans (hu n))
  have hs := (sq_lt_sq₀ (not_le.mp hh).le (by positivity)).mpr hb
  rw [div_pow,Real.sq_sqrt (by norm_num)] at hs
  have hp : 0<1-2*b^2 := by linarith only [hs]
  have ht : Tendsto (fun n => log (D n)) l atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hd)
  filter_upwards [he,ht.eventually (eventually_gt_atTop (16/(1-2*b^2))),
    ht.eventually (eventually_ge_atTop 0)] with n hn hi hj
  by_contra! hk
  have hw := (sq_lt_sq₀ (hu n) (not_le.mp hh).le).mpr hk
  linarith only [hn,(div_lt_iff₀ hp).mp hi,mul_le_mul_of_nonneg_right hw.le hj]

theorem balanced_sqrt_loss {ι : Type*} {l : Filter ι} {D : ι → ℕ} {Q : ι → ℝ[X]}
    (hd : Tendsto D l atTop)
    (he : ∀ᶠ n in l, Balanced (D n) (Q n) ∧
      (critical (D n) (Q n)).ncard=D n ∧ ¬Harmonic (D n) (Q n)) :
    ((1/Real.sqrt 2 : ℝ) : EReal)≤liminf
      (fun n => ((lostDirections (D n) (Q n)/Real.sqrt (D n) : ℝ) : EReal)) l := by
  apply sqrt_loss_limit hd (fun n => by positivity)
  filter_upwards [he,hd.eventually (eventually_ge_atTop 16)] with n hn hi
  exact hn.1.loss_bound hi hn.2.1 hn.2.2

theorem local_sqrt_loss {D : ℕ → ℕ} {Q : ℕ → ℝ[X]} (hd : Tendsto D atTop atTop)
    (he : ∀ n, LocalMaximum (D n) (Q n) ∧
      (critical (D n) (Q n)).ncard=D n ∧ ¬Harmonic (D n) (Q n)) :
    ((1/Real.sqrt 2 : ℝ) : EReal)≤liminf
      (fun n => ((lostDirections (D n) (Q n)/Real.sqrt (D n) : ℝ) : EReal)) atTop :=
  balanced_sqrt_loss hd (Eventually.of_forall (fun n => ⟨(he n).1.balanced,(he n).2⟩))

end
end StructureCompetition.BinaryForms
