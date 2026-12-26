module

public import PairRows.Restore

/-! Every element of the old space has the six expected coordinates. Hence the ten new coordinates are uniquely determined modulo that space. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {p : Base} {Y : ℝ[X]} {x : MainRows}

theorem aux_exists (hY : Y ∈ V p) : ∃ u, writeAux p u = Y := by
  obtain ⟨u,hu,a,rfl⟩ := splitRow hY
  obtain ⟨v,hv,b,rfl⟩ := splitRow hu
  obtain ⟨w,hw,c,rfl⟩ := splitRow hv
  obtain ⟨d,hd,e,rfl⟩ := splitRow hw
  obtain ⟨f,g,rfl⟩ := Submodule.mem_span_pair.mp hd
  refine ⟨![a,b,c,e,g,f],?_⟩
  simp [writeAux,smul_eq_C_mul]
  ring

theorem restore_unique (h : Y-writeRows p x ∈ V p) : restoreRows p Y = x := by
  obtain ⟨u,h⟩ := aux_exists h
  rw [sub_eq_iff_eq_add'.mp h.symm]
  exact (restore_both _ _ _).1

theorem restore_iff (hy : Y.natDegree ≤ 16) (hs : Y.coeff 15 = 0) :
    restoreRows p Y = x ↔ Y-writeRows p x ∈ V p := by
  refine ⟨fun h => ?_, restore_unique⟩
  rw [←h]
  exact restore_mod p hy hs

theorem realized_range (p : Base) (x : MainRows) (u : Auxiliary) :
    (writeRows p x + writeAux p u).natDegree ≤ 16 ∧
      (writeRows p x + writeAux p u).coeff 15 = 0 := by
  rw [←emit_arrange]
  exact ⟨emit_cap _ _,emit_missing _ _⟩

theorem cont_write {α : Type*} [TopologicalSpace α] {f : α → Base}
    {x : α → MainRows} {u : α → Auxiliary} (hf : Continuous f)
    (hx : Continuous x) (hu : Continuous u) :
    ContRows (fun z => writeRows (f z) (x z)+writeAux (f z) (u z)) := by
  simp only [← emit_arrange]
  apply cont_emit hf
  apply continuous_pi
  intro i
  fin_cases i <;> simp [arrange] <;> fun_prop

end
end MultiplicationBudget.ABCCommon
