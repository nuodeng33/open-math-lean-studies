module

public import StructureCompetition.BinaryForms.SignLaw

/-! Move every support representative into an arbitrary half-turn, transporting the signed contact powers. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {b x y t : ℝ} {S : Finset ℝ} {w : ℝ → ℝ}

theorem period_chart : period=Ioc (-(π/2)) (-(π/2)+π) := by
  rw [period,show -(π/2)+π=π/2 by ring]

theorem chart_step (hx : x∈Ioc b (b+π)) (hy : y∈Ioc b (b+π)) :
    chart x y=if x<y then y else y+π := by
  split
  · rename_i h
    exact chart_self ⟨h,by linarith only [hx.1,hy.2]⟩
  rename_i h
  have hv : chart x (y+π)=chart x y := toIocMod_add_right pi_pos _ _
  rw [←hv]
  exact chart_self ⟨by linarith only [hx.2,hy.1],by linarith only [h]⟩

theorem trace_chart (d : ℕ) (P : ℝ[X]) (b t : ℝ) :
    |traceForm d P (chart b t)|=|traceForm d P t| := by
  obtain ⟨j,hj⟩ := chart_shift b t
  conv_rhs => rw [hj,trace_shift,abs_mul,abs_pow,abs_zpow,abs_neg,abs_one,one_zpow,one_pow,one_mul]

theorem contact_power_shift (d : ℕ) (P : ℝ[X]) (b t c : ℝ) :
    (c*traceForm d P (chart b t)) • axis d (chart b t) =
      (c*traceForm d P t) • axis d t := by
  refine eq_of_pair ((axis_form _ _).scale _) ((axis_form _ _).scale _) (fun Q _ => ?_)
  rw [pair_scale,pair_scale,axis_pair,axis_pair]
  obtain ⟨j,hj⟩ := chart_shift b t
  have he : (((-1:ℝ)^j)^d)^2=1 := by
    rw [←sq_abs,abs_pow,abs_zpow,abs_neg,abs_one,one_zpow,one_pow,one_pow]
  conv_rhs => rw [hj,trace_shift,trace_shift]
  linarith only [congrArg (fun z => z*c*traceForm d P (chart b t)*traceForm d Q (chart b t)) he]

structure Lift (d : ℕ) (P : ℝ[X]) (b : ℝ) (S : Finset ℝ) (w : ℝ → ℝ) : Prop where
  unit : spectral d P=1
  loc : ∀ s∈S, s∈Ioc b (b+π)
  sign : ∀ s∈S, Active d P s
  pos : ∀ s∈S, 0<w s
  repr : P=mixture d S (fun s => w s * traceForm d P s)

theorem Lift.form (h : Lift d P b S w) : Form d P := h.repr.symm ▸ mixture_form _ _ _

theorem Support.lift (h : Support d P S w) : Lift d P (-(π/2)) S w :=
  ⟨h.unit,by rw [←period_chart]; exact h.location,h.sign,h.pos,h.repr⟩

theorem Lift.support (h : Lift d P (-(π/2)) S w) : Support d P S w :=
  ⟨h.unit,fun s hs => ⟨by rw [period_chart];exact h.loc _ hs,h.sign s hs⟩,h.pos,h.repr⟩

theorem Lift.shift (h : Lift d P b S w) (x : ℝ) :
    Lift d P x (S.image (chart x)) (fun t => w (chart b t)) := by
  refine ⟨h.unit,?_,?_,?_,h.repr.trans ?_⟩
  · intro s hs
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs
    exact chart_mem x t
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    rw [Active,trace_chart]
    exact h.sign _ ht
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    rw [chart_chart,chart_self (h.loc _ ht)]
    exact h.pos _ ht
  rw [mixture,mixture,Finset.sum_image (chart_inj h.loc x)]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [chart_chart,chart_self (h.loc _ ht),contact_power_shift]

end
end StructureCompetition.BinaryForms
