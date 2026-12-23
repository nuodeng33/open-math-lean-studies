module

public import StructureCompetition.BinaryForms.BoundaryBranch

/-! Closed-disk branches preserve the ratio equation, rotations and antipodal symmetry right up to the boundary. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric

variable {d : ℕ} {H : ℂ[X]} {q ζ : ℂ} {B : ℂ → ℂ}

structure ClosedRatio (d : ℕ) (H : ℂ[X]) (B : ℂ → ℂ) : Prop extends RatioBranch d H B where
  closed : ContinuousOn B (closedBall 0 1)

theorem DiskData.closed_branch (h : DiskData d H) : ∃ B, ClosedRatio d H B := by
  obtain ⟨B,hb⟩ := h.branch
  obtain ⟨T,ht,_,hc⟩ := hb.extension
  exact ⟨T,ht,hc⟩

theorem mem_closed_disk {z : ℂ} : z∈closedBall (0:ℂ) 1 ↔ ‖z‖≤1 := by
  rw [mem_closedBall,dist_zero_right]

theorem ClosedRatio.graph (h : ClosedRatio d H B) (hq : q∈closedBall 0 1) :
    (q,B q)∈ratioGraph d H := by
  have hm : MapsTo (fun z => (z,B z)) unitDisk (ratioGraph d H) :=
    fun z hz => ⟨(mem_disk.mp hz).le,(mem_disk.mp (h.inside z hz)).le,h.root _ hz⟩
  have hc : ContinuousOn (fun z => (z,B z)) (closure unitDisk) :=
    continuousOn_id.prodMk (disk_closure.symm ▸ h.closed)
  have he := hm.closure_of_continuousWithinAt (fun z hz => (hc _ hz).mono subset_closure)
  rw [disk_closure,(ratio_closed _ _).closure_eq] at he
  exact he hq

theorem ClosedRatio.boundary_root (h : ClosedRatio d H B) (hq : ‖q‖=1) :
    ratioEquation d H q (B q)=0 := (h.graph (mem_closed_disk.mpr hq.le)).2.2

theorem ClosedRatio.turn (h : ClosedRatio d H B) (hζ : ζ^d=1) :
    ClosedRatio d H (turnedRatio B ζ) := by
  refine ⟨h.turned hζ,(h.closed.comp (f := fun z => ζ*z) (by fun_prop) ?_).const_mul ζ⟩
  intro z hz
  rw [mem_closed_disk,norm_mul,norm_root_unity h.data.positive hζ,one_mul]
  exact mem_closed_disk.mp hz

theorem ClosedRatio.odd_closed (h : ClosedRatio d H B) (hq : ‖q‖=1) :
    inverseTrace B (-q)= -inverseTrace B q := by
  have hc : ContinuousOn (inverseTrace B) (closedBall 0 1) := continuousOn_id.mul h.closed
  have hv : ContinuousOn (fun z => inverseTrace B (-z)+inverseTrace B z) (closedBall 0 1) :=
    (hc.comp (f := fun z => -z) (by fun_prop)
      (fun z hz => mem_closed_disk.mpr (by rw [norm_neg];exact mem_closed_disk.mp hz))).add hc
  rw [←disk_closure] at hv
  have hm : q∈closure unitDisk := disk_closure.symm ▸ mem_closed_disk.mpr hq.le
  exact eq_neg_of_add_eq_zero_left (((hv q hm).mono subset_closure).eq_const_of_mem_closure hm
    (fun z hz => by rw [h.odd_inverse hz,neg_add_cancel]))

end
end StructureCompetition.BinaryForms
