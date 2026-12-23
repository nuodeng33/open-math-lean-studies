module

public import StructureCompetition.BinaryForms.RatioCover
public import Mathlib.Analysis.Convex.Contractible

/-! A prescribed simple ratio determines a single-valued holomorphic branch throughout the open disk. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open Metric

variable {d : ℕ} {H : ℂ[X]} {q t : ℂ} {B : ℂ → ℂ}

def unitDisk : Set ℂ := ball 0 1

theorem mem_disk {z : ℂ} : z∈unitDisk ↔ ‖z‖<1 := by
  rw [unitDisk,mem_ball,dist_zero_right]

theorem disk_open : IsOpen unitDisk := isOpen_ball

theorem disk_zero : 0∈unitDisk := mem_disk.mpr (by simp)

structure RatioBranch (d : ℕ) (H : ℂ[X]) (B : ℂ → ℂ) : Prop where
  data : DiskData d H
  cont : ContinuousOn B unitDisk
  root : ∀ q∈unitDisk, ratioEquation d H q (B q)=0
  inside : ∀ q∈unitDisk, q*B q∈unitDisk

theorem DiskData.lift (h : DiskData d H) (hq : q∈unitDisk)
    (he : ratioEquation d H q t=0) (ht : q*t∈unitDisk) :
    ∃ B, RatioBranch d H B ∧ B q=t := by
  classical
  let _ : ContractibleSpace unitDisk := (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,disk_zero⟩
  let _ := disk_open.locallyPathConnectedSpace
  let p : ratioGraph d H := ⟨(q,t),(mem_disk.mp hq).le,(mem_disk.mp ht).le,he⟩
  let f : C(↥unitDisk,ℂ) := ⟨Subtype.val,continuous_subtypeVal⟩
  obtain ⟨F,⟨hF,hx⟩,_⟩ := h.covering.existsUnique_continuousMap_lifts
    (a₀ := ⟨q,hq⟩) (e₀ := p) f rfl (fun z => z.property)
  let B (w : ℂ) := if hw : w∈unitDisk then (F ⟨w,hw⟩).val.2 else 0
  have hb (w : unitDisk) : B w=(F w).val.2 := by simp only [B,dite_eq_left w.property]
  have hg (w : ℂ) (hw : w∈unitDisk) : (w,B w)∈ratioGraph d H := by
    have hh : (F ⟨w,hw⟩).val.1=w := congrFun hx ⟨w,hw⟩
    exact (show (F ⟨w,hw⟩).val=(w,B w) from Prod.ext hh (hb ⟨w,hw⟩).symm) ▸
      (F ⟨w,hw⟩).property
  refine ⟨B,⟨h,?_,fun w hw => (hg w hw).2.2,fun w hw => mem_disk.mpr
    (h.inside (mem_disk.mp hw) (hg w hw).2.2 (hg w hw).2.1)⟩,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (show unitDisk.domRestrict B=(fun w => (F w).val.2) from funext hb).symm ▸
      (continuous_snd.comp (continuous_subtypeVal.comp F.continuous))
  exact (hb ⟨q,hq⟩).trans (congrArg (fun z : ratioGraph d H => z.val.2) hF)

theorem DiskData.branch (h : DiskData d H) : ∃ B, RatioBranch d H B := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (H.eval 0) h.positive
  obtain ⟨B,hb,_⟩ := h.lift disk_zero ((ratio_center h.positive).mpr ht)
    (by rw [zero_mul];exact disk_zero)
  exact ⟨B,hb⟩

theorem RatioBranch.diff (h : RatioBranch d H B) (hq : q∈unitDisk) :
    DifferentiableAt ℂ B q := by
  obtain ⟨T,ht⟩ := local_ratio h.data.positive (h.root _ hq)
    (h.data.regular _ (mem_disk.mp (h.inside q hq)))
  have he : T=ᶠ[𝓝 q] B := ht.matches tendsto_id
    (h.cont.continuousAt (disk_open.mem_nhds hq))
    ((disk_open.eventually_mem hq).mono (fun w hw => h.root w hw))
  exact ht.diff.congr_of_eventuallyEq he.symm

end
end StructureCompetition.BinaryForms
