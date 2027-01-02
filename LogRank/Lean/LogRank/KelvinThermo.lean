module

public import LogRank.KelvinTransfer
public import LogRank.ThermoError

/-! The same turn bounds certify every fixed amount of heat in the admissible interval. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

open Set

def profile (β : I → ℕ) (t : ℝ) (i : I) := exp (-(max (t - bandTime (β i)) 0) / 4)

def Schedule (M : Matrix I (I × I) ℝ) (d m : ℕ) (r T : ℝ) (β : I → ℕ) (ε : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T,
    Thermo.Run M (fun i => W T (β i) t) (profile β t) (fun i => profile β t i ^ 2)
      (fun i => g (β i) t) d m r ε

omit [Fintype I] in
theorem sigma_valid (β : I → ℕ) (hc : 0 ≤ c) (hc' : c ≤ 1/100) (t : ℝ) :
    Thermo.Valid (fun i => sigma c (β i) t) :=
  fun _ => ⟨le_trans (by norm_num) (sigma_lower hc _ _),sigma_upper hc hc' _ _⟩

theorem perturb_of_run {ρ κ : I → ℝ}
    (x : Thermo.Run M (fun i => W T (β i) t) ρ κ (fun i => g (β i) t) d m r ε)
    (hb : ∀ i, (b (β i) t)^2 ≤ 8 * κ i * g (β i) t)
    (hc : 0 ≤ c) (hc' : c ≤ 1/100) : Perturb M d r T β c t ε :=
  fun _ hq => x.error (sigma_valid β hc hc' t) hb hq

theorem Schedule.budget (x : Schedule M d m r T β ε) (hT : 0 ≤ T) (he : ε ≤ 1/8)
    (hc : 0 ≤ c) (hc' : c ≤ 1/100) : Budget M d r T β c ε := by
  refine ⟨(x 0 ⟨le_rfl,hT⟩).deg,hc,by linarith only [hc'],he,?_⟩
  intro t ht
  refine perturb_of_run (x t ht) (fun i => ?_) hc hc'
  exact (Thermo.b_sq_rate (β i) t).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) (g_pos _ _).le)

theorem schedule (hd : 1 ≤ d) (hl : d ≤ 2^m)
    (hr : 0 < r) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : 2^40 * ((m:ℝ)+2) * √(d:ℝ) ≤ ε * r)
    (h : ∀ t ∈ Icc 0 T, Thermo.Cert M (fun i => W T (β i) t)
      (profile β t) (fun i => profile β t i ^ 2)) :
    Schedule M d m r T β ε := by
  intro t ht
  have hp (i) : 0 < profile β t i := exp_pos _
  have hu (i) : profile β t i ≤ 1 := Thermo.rate_one _ _
  have hw (i) : profile β t i ^ 2 ≤ profile β t i := by
    rw [sq]
    exact mul_le_of_le_one_right (hp i).le (hu i)
  exact ⟨h t ht,fun i => sq_pos_of_pos (hp i),fun i => (hw i).trans (hu i),hw,
    fun _ => Thermo.rate_le _ _,hd,hl,hr,he,he',hs⟩

end LogRank.Kelvin
