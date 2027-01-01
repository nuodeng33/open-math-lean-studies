module

public import LogRank.FacetFlowDichotomy

/-! Finite log-pressure descent produces a removable family on every sufficiently large restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {K e : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {z : Y → Z → ℝ} {Q F : Matrix Z (H × L) ℝ}

open HalveFlow PaneFlow

variable {p q : Pair H L} {i : Y}

variable {d g n : ℕ} {M : Y → Matrix H (Fin n) ℝ} {N : Y → Matrix L (Fin n) ℝ}
    {r : Y → ℝ}

variable [Nonempty H] [Nonempty L]

theorem Job.inner (h : Job K s x y z T F) (hb : Pulse.Budget d e g K)
    (hr : Ready K e U x y z Q s) (ht : T ⊆ U) (hn : T.Nonempty)
    (hl : log ((U.card:ℝ) / T.card) ≤ (K:ℝ)^49000) :
    display K s F := by
  have hk := h.real
  have hp : 0 < (K:ℝ) := by linarith
  have hk2 : 2 ≤ (K:ℝ) := by linarith
  obtain ⟨h₀,hcap⟩ := h.start (fun j hj => hr.xunit j (ht hj)) (fun j hj => hr.yunit j (ht hj))
  by_contra hfail
  refine fall (R := 1/(K:ℝ)^12002) (D := (K:ℝ)^28000) (n := K^16000)
    (Pair.live K F x y z) (fun p i => p.fuel K F (z i))
    hn (by positivity) h₀ ?_ (fun _ _ h _ hi => (h _ hi).1) ?_
  · intro j hj
    apply (hcap j hj).trans_lt
    rw [Nat.cast_pow,mul_one_div,lt_div_iff₀ (by positivity),← pow_add]
    exact pow_lt_pow_right₀ (by linarith : 1 < (K:ℝ)) (by decide)
  intro V hv hv' hvc p hlive
  rw [Nat.cast_pow,← pow_add] at hvc
  obtain ⟨A,ha,han,hac,j,b,M,N,r,hj,hs,hg,hpair⟩ :=
    h.common hb hr.left hr.out hv hv' hlive
  have htc : log ((T.card:ℝ)/A.card) ≤ (K:ℝ)^45000 :=
    (log_cost hn hv' han hvc hac).trans (cost_steps hk2 (by decide) (by decide))
  have huc : log ((U.card:ℝ)/A.card) ≤ (K:ℝ)^50000 :=
    (log_cost hr.nonempty hn han hl htc).trans (cost_steps hk2 (by decide) (by decide))
  obtain ⟨W,hw,hwn,hwc,u,hu,hu',q,hx,hy,hs'⟩ :=
    (dichotomy h.hk h.hf hj (ha.trans (hv.trans ht)) han huc hr.xtail hr.ytail hs hg hpair).resolve_left hfail
  refine ⟨W,hw.trans ha,hwn,?_,q,h.progress hv (hw.trans ha) hlive hu hu' hx hy hs'⟩
  exact (log_cost hv' han hwn hac hwc).trans (cost_steps hk2 (by decide) (by decide))

end LogRank.FacetFlow
