module

public import RankCompetition.TR05.FanBoxes

/-!
Coordinates that vanish under a prescribed projection span a space
of genuine rank-one data. A two-site rectangle places the sum of its
endpoint columns in that same space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

namespace Vertices
variable {B W : Type} [AddCommGroup W] [Module ℝ W]
  (C : Chart K Q) (P : (Q → ℝ) →ₗ[ℝ] W)

def zeros := Submodule.span ℝ {v | ∃ z : K → ℝ, C.val z = v ∧ P v = 0}

theorem member (x : K → ℝ) (h : P (C.val x) = 0) :
    C.val x ∈ zeros C P := Submodule.subset_span ⟨x,rfl,h⟩

theorem holds (q : Q) (h : P (point C q) = 0) :
    point C q ∈ zeros C P := member _ _ _ h

variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} (p : Full n)
  (T : (Cell n S → ℝ) →ₗ[ℝ] W)

theorem tie (a b : Cell n S) (hn : a ≠ b)
    (hs : ∀ q, Box a b q → q ≠ a → q ≠ b → T (point (chart p S) q) = 0)
    (he : T (point (chart p S) a) + T (point (chart p S) b) = 0) :
    point (chart p S) a + point (chart p S) b ∈ zeros (chart p S) T := by
  let U := zeros (chart p S) T
  have h := member _ T _ ((box_value p T a b hn hs).mpr he)
  have hu (q) (h₁ : Box a b q) (h₂ : q ≠ a) (h₃ : q ≠ b) :
      U.mkQ (point (chart p S) q) = 0 :=
    (Submodule.Quotient.mk_eq_zero U).mpr (holds _ _ q (hs q h₁ h₂ h₃))
  have hx := (box_value p U.mkQ a b hn hu).mp ((Submodule.Quotient.mk_eq_zero U).mpr h)
  rw [← map_add] at hx
  exact (Submodule.Quotient.mk_eq_zero U).mp hx

variable [Fintype Q]

theorem covers (lift : W →ₗ[ℝ] (Q → ℝ))
    (h : ∀ q, point C q - lift (P (point C q)) ∈ zeros C P) :
    P.ker ≤ zeros C P := by
  intro v hv
  have he : v ∈ Submodule.span ℝ (Set.range (point C)) := by rw [spans];trivial
  have hh : v - lift (P v) ∈ zeros C P := by
    clear hv
    induction he using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨q,rfl⟩ := hv
      exact h q
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add,map_add,add_sub_add_comm]
      exact Submodule.add_mem _ ha hb
    | smul a b _ hb =>
      rw [map_smul,map_smul,← smul_sub]
      exact Submodule.smul_mem _ _ hb
  simpa only [LinearMap.mem_ker.mp hv,map_zero,sub_zero] using hh

end Vertices

end RankCompetition.TR05.Fan
