module

public import StructureCompetition.Marks45.Fourth
public import StructureCompetition.Marks45.Secant

/-!
# Genuine sixth and seventh gates on the recovered plane

NIL-PHYSICAL-44.md §1. The two ordered positions can be interchanged
without changing the full readout space. The construction works at a
reciprocal position equal to zero.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

abbrev plane (R : Reg) (f g : ℝ[X]) := augment (augment R g) f

variable {p q a : ℝ} {f g : ℝ[X]} {R : Reg}

theorem plane_secant (hn : p ≠ q) (R : Reg) (a : ℝ) (f g : ℝ[X]) :
    augment (augment R (secant a p f g)) (secant a q f g) = plane R f g := by
  let W := augment (augment R (secant a p f g)) (secant a q f g)
  have hu : secant a p f g ∈ W := old_mem (new_mem _ _)
  have hv : secant a q f g ∈ W := new_mem _ _
  obtain ⟨hf,hg⟩ := factors_mem hn hu hv
  have h (v : ℝ) : secant a v f g ∈ plane R f g :=
    secant_mem (new_mem _ _) (old_mem (new_mem _ _)) _ _
  exact le_antisymm (augment_le (augment_le (le_sup_left.trans le_sup_left) (h _)) (h _))
    (augment_le (augment_le (le_sup_left.trans le_sup_left) hg) hf)

theorem program_secant (hn : p ≠ q) (hp : oneProduct R (secant a p f g))
    (hq : oneProduct R (secant a q f g)) : Program R 2 (plane R f g) := by
  rw [← plane_secant hn R a]
  exact program_extend (program_extend Program.start hp) (oneProduct_mono hq le_sup_left)

abbrev sixth (t U : ℝ[X]) (z : Chart) := plane (fourth t U z.1) (F t U z) (G t U z)
abbrev seventh (t U : ℝ[X]) (z : Chart) := augment (sixth t U z) (F t U z*G t U z)

variable {t U : ℝ[X]} {A B D μ : ℝ} {z : Chart}

theorem Table.sixth_program (h : Table t U A B D μ) (hs : Strict z) :
    Program initial 6 (sixth t U z) := by
  obtain ⟨p,q,hn,hp,hq⟩ := real_pair.mp hs.distinct
  have hu := h.marked (hs.split p hp)
  have hv := h.marked (hs.split q hq)
  rw [at_position t U hp] at hu
  rw [at_position t U hq] at hv
  exact compose_program (h.fourth_program hs.fourth)
    (program_secant (a:=z.1 8) (f:=F t U z) (g:=G t U z) hn hu hv)

theorem Table.seventh_program (h : Table t U A B D μ) (hs : Strict z) :
    Program initial 7 (seventh t U z) :=
  (h.sixth_program hs).gate (new_mem _ _) (old_mem (new_mem _ _))

theorem output_mem (t U : ℝ[X]) (z : Chart) : output t U z ∈ seventh t U z :=
  (seventh t U z).add_mem (new_mem _ _) (old_mem (old_mem (old_mem (freePart_mem _ _ _))))

theorem early_le (t U : ℝ[X]) (z : Chart) : early ≤ seventh t U z :=
  le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))

theorem physical_program (a b c τ : ℝ) {z : Chart} (hs : Strict z) :
    let t : ℝ[X] := X^4+C a*X^2+C b*X+C c
    let U : ℝ[X] := C τ*X
    Program initial 7 (seventh t U z) ∧
      ∀ e ∈ early, output t U z + e ∈ seventh t U z :=
  ⟨(table_rule a b c τ).seventh_program hs,
    fun _ he => (seventh _ _ z).add_mem (output_mem _ _ _) (early_le _ _ _ he)⟩

end
end StructureCompetition.Marks45
