import WeaveProgram

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {B C : Type*} [Fintype B] {e : B → Finset C} {w : B → ℕ} {N D : ℤ}
variable {n : B → ℕ} {d : UnitSlots n × Bool → ℤ} {f : UnitSlots n → C}

def occurs (d : UnitSlots n × Bool → ℤ) (f : UnitSlots n → C) (s : Set C) (L : ℤ) :=
  CurveArises d (Within (tag f) s) (L+1)

omit [Fintype B] in
theorem setMissing {b : B} (he : 1 < (e b).card) (c : C) :
    ¬(e b : Set C) ⊆ {c} := by
  intro hh
  obtain ⟨x,hx,hne⟩ := exists_mem_ne he c
  exact hne (hh hx)

theorem noSolo (h : Timetable e w N n f d D) (he : ∀ b, 1 < (e b).card)
    (c : C) : ¬occurs d f {c} (N*D) := by
  intro he'
  obtain ⟨b,hb,_⟩ := (h.2.2.2 {c} _ (le_refl _) ).mp he'
  exact setMissing (e:=e) (he b) c hb

theorem exactBirth (h : Timetable e w N n f d D) (s : Set C) (b : B)
    (he : ↑(e b) ⊆ s) (hN : (w b:ℤ) ≤ N)
    (hw : ∀ a, ↑(e a) ⊆ s → w b ≤ w a) :
    occurs d f s (D*(w b:ℤ)) ∧ ∀ L < D*(w b:ℤ), ¬occurs d f s L := by
  have hr := h.2.1
  have h0 : D*(w b:ℤ) ≤ N*D := by
    rw [mul_comm N]
    exact mul_le_mul_of_nonneg_left hN hr.le
  refine ⟨(h.2.2.2 s _ h0).mpr ⟨b,he,le_refl _⟩,?_⟩
  intro L hl hc
  obtain ⟨a,ha,hx⟩ := (h.2.2.2 s L (hl.le.trans h0)).mp hc
  have hy : (w b:ℤ) ≤ (w a:ℤ) := by exact_mod_cast hw a ha
  exact hl.not_ge ((mul_le_mul_of_nonneg_left hy hr.le).trans hx)

theorem absent (h : Timetable e w N n f d D) (s : Set C)
    (he : ∀ b, ¬↑(e b) ⊆ s) : ¬occurs d f s (N*D) := by
  intro hs
  obtain ⟨b,hb,_⟩ := (h.2.2.2 s _ (le_refl _)).mp hs
  exact he b hb

end
end FiniteHodge
