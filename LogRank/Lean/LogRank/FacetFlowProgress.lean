module

public import LogRank.FacetFlowBegin
public import LogRank.FacetFlowCharge

/-! A large marginal consumes pressure while preserving both inverse norm bounds. -/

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

def lower (K : ℕ) (F : Matrix Z (H × L) ℝ) (z : Y → Z → ℝ)
    (p q : Pair H L) (i : Y) (u : ℝ) : Prop :=
  pot K (p.act F (z i)) * (u/2) ≤
    8 * (K:ℝ) * (pot K (p.act F (z i)) - pot K (q.act F (z i)))

theorem Job.progress {u : ℝ} (h : Job K s x y z T F)
    (ht : U ⊆ T) (hv : V ⊆ U) (hl : Pair.live K F x y z U p)
    (hu : 1 / (K:ℝ)^12000 < u) (hm : u ≤ 1)
    (hx : ∀ i ∈ V, test q.W (x i) ≤ test p.W (x i) + 5*u/(K:ℝ)^4)
    (hy : ∀ i ∈ V, test q.R (y i) ≤ test p.R (y i) + 5*u/(K:ℝ)^4)
    (hs : ∀ i ∈ V, lower K F z p q i u) :
    Pair.live K F x y z V q ∧
      ∀ i ∈ V, q.fuel K F (z i) + 1 / (K:ℝ)^12002 ≤ p.fuel K F (z i) := by
  suffices hh : ∀ i ∈ V, (0 ≤ q.fuel K F (z i) ∧
      test q.W (x i) + q.fuel K F (z i) / (K:ℝ)^2 ≤ 2 ∧
      test q.R (y i) + q.fuel K F (z i) / (K:ℝ)^2 ≤ 2) ∧
      q.fuel K F (z i) + 1 / (K:ℝ)^12002 ≤ p.fuel K F (z i) from
    ⟨fun j hj => (hh j hj).1, fun j hj => (hh j hj).2⟩
  intro j hj
  have hh := hl.bound (hv hj)
  have hprev := h.fuel (p := p) (ht (hv hj))
    (hh.1.trans (by norm_num)) (hh.2.trans (by norm_num))
  have htmp := (log_room h.real hu hm le_rfl).2.1
  have hnew := h.fuel (p := q) (ht (hv hj))
    (by linarith only [hh.1,hx j hj,htmp]) (by linarith only [hh.2,hy j hj,htmp])
  have hdiff : u / (16 * (K:ℝ)) ≤ p.fuel K F (z j) - q.fuel K F (z j) := by
    rw [Pair.fuel,Pair.fuel,add_sub_add_left_eq_sub]
    exact log_pay h.real hprev.1 hnew.1 (hs j hj)
  obtain ⟨hr,_,hd⟩ := log_room h.real hu hm hdiff
  rw [sub_div] at hd
  refine ⟨⟨hnew.2.1,?_,?_⟩,?_⟩
  · linarith only [(hl j (hv hj)).2.1,hx j hj,hd]
  · linarith only [(hl j (hv hj)).2.2,hy j hj,hd]
  · linarith only [hr]

end LogRank.FacetFlow
