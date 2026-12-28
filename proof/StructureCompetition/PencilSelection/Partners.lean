module

public import StructureCompetition.PencilSelection.TiltPlan

/-!
# Actual analytic inputs for each product

The center of the two monic operands is the normalized square
representative. Add and subtract half of the difference prescribed
by the positive quadratic coordinate.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


structure Partners where
  left : ℝ[X]
  right : ℝ[X]

def Partners.prod (g : Partners) := g.left * g.right

def Entry.partners (E : Entry) (P : Prefix) (q : ℝ[X]) (s : ℝ) : Partners :=
  let d := C (1/2:ℝ) * P.operand (E.input s)
  ⟨q+d,q-d⟩

structure IsMark (P : Prefix) (F G : ℝ[X]) (x : ℝ) (g : Partners) : Prop where
  left : g.left ∈ P.V
  right : g.right ∈ P.V
  first : monicTwelve g.left
  second : monicTwelve g.right
  old : F+C x*G-g.prod ∈ P.V

variable {P : Prefix} {F G q d e : ℝ[X]} {D : Chart} {t s : ℝ} {g : Partners}

theorem IsMark.marked (h : IsMark P F G t g) : mark P F G t :=
  ⟨g.left,h.left,g.right,h.right,h.first,h.second,h.old⟩

theorem IsMark.genuine (h : IsMark P F G t g) : Genuine P g.prod :=
  ⟨g.left,h.left,g.right,h.right,h.first,h.second,rfl⟩

theorem IsCenter.realize (h : IsCenter P F G D t q) (hh : P.h ≠ 0)
    (hp : 0 < (D.fiber P t).p) (he : d+C t*e = (D.fiber P t).error P s) :
    IsMark P (F+d) (G+e) t ((D.fiber P t).partners P q s) := by
  let E := D.fiber P t
  let A := P.operand (E.input s)
  let B := C (1/2:ℝ)*A
  have ha : A ∈ P.U := operand_mem _ _
  have hb : B ∈ P.U := mul_C_mem _ ha
  have hl : q+B ∈ P.V ∧ monicTwelve (q+B) := by
    obtain ⟨f,hf,rfl⟩ := h.form
    rw [add_assoc]
    exact twelve_input P (P.U.add_mem hf hb)
  have hr : q-B ∈ P.V ∧ monicTwelve (q-B) := by
    obtain ⟨f,hf,rfl⟩ := h.form
    rw [add_sub_assoc]
    exact twelve_input P (P.U.sub_mem hf hb)
  refine ⟨hl.1,hr.1,hl.2,hr.2,?_⟩
  have hv := polar_mem P (E.input s) (E.input s)
  have hp' : 0 < E.p := hp
  rw [input_polar P hp',← pow_two] at hv
  have hs : A^2 - (P.rows E.rows - 4*E.error P s) ∈ P.V := by
    rw [← discrepancy P hh,sub_sub_cancel]
    exact hv
  apply four_remove P
  change 4*(F+d+C t*(G+e)-(q+B)*(q-B)) ∈ P.V
  have h₂ : 2*B = A := half_mul A
  change d+C t*e = E.error P s at he
  rw [← he,← h₂] at hs
  convert P.V.sub_mem hs h.eq using 1
  dsimp only [E]
  ring

structure AnalyticPartners {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Z → Partners) (a : Z) : Prop where
  left : AnalyticRows (fun z => (f z).left) a
  right : AnalyticRows (fun z => (f z).right) a

theorem EntryAnalytic.partners {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {E : Z → Entry} {a : Z} {u : Z → ℝ} {f : Z → ℝ[X]} (h : EntryAnalytic E a)
    (P : Prefix) (hp : 0 < (E a).p) (hs : ContDiffAt ℝ ω u a) (hf : AnalyticRows f a) :
    AnalyticPartners (fun z => (E z).partners P (f z) (u z)) a := by
  have hd : AnalyticRows (fun z => C (1/2:ℝ)*P.operand ((E z).input (u z))) a :=
    (h.operand P hp hs).scale contDiffAt_const
  exact ⟨hf.add hd,hf.sub hd⟩

end
end StructureCompetition.PencilSelection
