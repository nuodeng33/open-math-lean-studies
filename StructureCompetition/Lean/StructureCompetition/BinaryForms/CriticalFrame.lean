module

public import StructureCompetition.BinaryForms.FullArc

/-! All projective critical directions lifted into the half-turn starting at one active direction. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}

structure CriticalFrame (d : ℕ) (P : ℝ[X]) (b : ℝ) (S : Finset ℝ) : Prop where
  form : Form d P
  unit : spectral d P=1
  varies : Nonconstant d P
  base : Active d P b
  size : S.card=d
  marks : ∀ t, t∈S ↔ t∈Ioc b (b+π) ∧ traceForm d (rotor d P) t=0

theorem make_frame (hp : Form d P) (hu : spectral d P=1) (hn : Nonconstant d P)
    (hc : (critical d P).ncard=d) :
    ∃ b S, CriticalFrame d P b S := by
  obtain ⟨b,_,he⟩ := spectral_contact d P
  have hf : (critical d P).Finite := (direction_count hp.rotor (rotor_ne_zero hp hn)).1
  let T := hf.toFinset
  have loc (t) (ht : t∈T) : t∈Ioc (-(π/2)) (-(π/2)+π) :=
    period_chart ▸ (hf.mem_toFinset.mp ht).1
  refine ⟨b,T.image (chart b),hp,hu,hn,he.trans hu,?_,fun t => ?_⟩
  · rw [Finset.card_image_of_injOn (chart_inj loc _)]
    exact (Set.ncard_eq_toFinset_card _ hf).symm.trans hc
  constructor
  · intro ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨chart_mem _ _,?_⟩
    rw [←abs_eq_zero,trace_chart,(hf.mem_toFinset.mp hx).2,abs_zero]
  rintro ⟨ht,hz⟩
  refine Finset.mem_image.mpr ⟨chart (-(π/2)) t,hf.mem_toFinset.mpr ⟨?_,?_⟩,?_⟩
  · rw [period_chart]
    exact chart_mem _ _
  · rw [←abs_eq_zero,trace_chart,hz,abs_zero]
  rw [chart_chart,chart_self ht]

theorem CriticalFrame.location (h : CriticalFrame d P b S) (t) (ht : t∈S) :
    t∈Ioc b (b+π) := ((h.marks t).mp ht).1

theorem CriticalFrame.end_mem (h : CriticalFrame d P b S) : b+π∈S := by
  refine (h.marks _).mpr ⟨⟨by linarith [pi_pos],le_rfl⟩,?_⟩
  rw [antipodal,contact_stationary h.form h.unit.le h.base,mul_zero]

theorem CriticalFrame.base_notMem (h : CriticalFrame d P b S) : b∉S :=
  fun e => (h.location _ e).1.false

open Classical in
theorem CriticalFrame.active_count (h : CriticalFrame d P b S) :
    (S.filter (fun t => Active d P t)).card=(contacts d P).ncard := by
  let T := S.filter (fun t => Active d P t)
  let c := -(π/2)
  have he : contacts d P=(T.image (chart c) : Set ℝ) := by
    ext t
    constructor
    · intro ht
      have hs : chart b t∈S := (h.marks _).mpr ⟨chart_mem _ _,by
        rw [←abs_eq_zero,trace_chart,contact_stationary h.form h.unit.le ht.2,abs_zero]⟩
      refine Finset.mem_image.mpr ⟨chart b t,Finset.mem_filter.mpr ⟨hs,?_⟩,?_⟩
      · rw [Active,trace_chart]
        exact ht.2
      rw [chart_chart,chart_self (show t∈Ioc c (c+π) from period_chart ▸ ht.1)]
    intro ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨by rw [period_chart];exact chart_mem _ _,?_⟩
    rw [Active,trace_chart]
    exact (Finset.mem_filter.mp hx).2
  rw [he,Set.ncard_coe_finset,Finset.card_image_of_injOn
    ((chart_inj h.location c).mono (fun _ ht => (Finset.mem_filter.mp ht).1))]

end
end StructureCompetition.BinaryForms
