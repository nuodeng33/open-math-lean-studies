module

public import StructureCompetition.Physical45.CountFactors

/-! NIL-PHYSICAL-44. The degree-20 polynomial is the actual operand of the last product after reversing the shift. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

open PencilSelection Marks45

structure LastProduct (p F G : ℝ[X]) : Prop where
  upper : F.natDegree = 24
  lower : G.natDegree = 20
  gate : ∃ R : Reg, Program initial 6 R ∧ F ∈ R ∧ G ∈ R ∧
    ∃ u : ℝ, u ≠ 0 ∧ p-u • (F*G) ∈ R

theorem last_restored {z : Marks45.Chart} {e : ℝ[X]} {u : ℝ} (a b c τ t : ℝ)
    (hs : Strict z) (he : e ∈ early) (hu : u ≠ 0) :
    let Q := Physical45.quartic a b c
    let U := C τ*X
    LastProduct (restore Q U z e u t) (taylor t (F Q U z)) (taylor t (G Q U z)) := by
  let Q := Physical45.quartic a b c
  let U := C τ*X
  have h₁ : Program initial 6 (sixth Q U z) := (table_rule a b c τ).sixth_program hs
  have h₂ : F Q U z ∈ sixth Q U z := new_mem _ _
  have h₃ : G Q U z ∈ sixth Q U z := old_mem (new_mem _ _)
  have hw : freePart Q U z.1 + e ∈ fourth Q U z.1 :=
    (fourth Q U z.1).add_mem (freePart_mem Q U z.1) (old_mem (old_mem he))
  have hd := physical_output a b c τ z
  refine ⟨(natDegree_taylor ..).trans hd.2.1.degree,(natDegree_taylor ..).trans hd.1.degree,
    _,h₁.translate t,Submodule.mem_map.mpr ⟨_,h₂,rfl⟩,Submodule.mem_map.mpr ⟨_,h₃,rfl⟩,
    u,hu,Submodule.mem_map.mpr ⟨_,mul_C_mem u (old_mem (old_mem hw)),?_⟩⟩
  simp only [restore,Marks45.output,map_add,taylor_mul,taylor_C,smul_eq_C_mul,Q,U]
  ring

namespace Center

def undoTime (P : Physical45.Ambient) (r : ℝ) := -(r*shift P r)

variable (y : Center)

def lowerActual (P : Physical45.Ambient) (r : ℝ) (z : Marks45.Chart) :=
  taylor (undoTime P r) (y.lower (y.scale P r) z)

theorem last_product {P : Physical45.Ambient} {r : ℝ} {z : Marks45.Chart}
    (hl : lead P r ≠ 0) (hτ : y.scale P r ≠ 0) (hs : Strict z) (he : y.isRoot P r z) :
    ∃ f, LastProduct (y.raw P r) f (y.lowerActual P r z) := by
  have ha := (y.adjust_iff hl hτ z).mp ((y.root_iff hτ).mp he)
  rw [← y.actual_restore hl z]
  exact ⟨_,last_restored y.a y.b y.c (y.scale P r) (undoTime P r) hs ha hl⟩

end Center

end
end StructureCompetition.Physical45
