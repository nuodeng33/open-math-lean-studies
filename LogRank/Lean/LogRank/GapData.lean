module

public import LogRank.GapVector
public import LogRank.JetPositive

/-! Five fixed real points suffice for every gap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square

def point : Option (Bool × Bool) → Bool → ℝ
  | none => 0
  | some (b,c) => Pi.single b (if c then -1 else 1)

theorem stencil (b : Bool) (x : ℝ) :
    Pi.single (doubleWord b) x =
    (x/2) • (Jet.eval (point (some (b,false))) +
       Jet.eval (point (some (b,true))) - Jet.eval (point none)) -
       (x/2) • Jet.eval (point none) := by
  funext a
  obtain ⟨w,hw⟩ := a
  match w with
  | [] => simp [doubleWord,Jet.eval]
  | [u] => cases u <;> cases b <;> simp [doubleWord,Jet.eval,point]
  | [u,v] =>
    cases u <;> cases v <;> cases b <;> simp [doubleWord,Jet.eval,point] <;> ring
  | _::_::_::_ => simp at hw

theorem output_mem (l : ℕ) : vector l ∈ positive point none := by
  have hp (b c : Bool) : Jet.eval (point (some (b,c))) ∈ space (d := 2) point none := by
    simpa only [show point none = 0 by rfl,sub_zero] using
      eval_mem (d := 2) point none (some (b,c))
  have hz : Jet.eval (point none) ∈ space (d := 2) point none := by
    simpa only [show point none = 0 by rfl,sub_zero] using eval_mem (d := 2) point none none
  have hm (b : Bool) : Pi.single (doubleWord b) (coef l b) ∈ space point none := by
    rw [stencil]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.add_mem _ (hp _ _) (hp _ _)) hz))
        (Submodule.smul_mem _ _ hz)
  exact (mem_positive point none).mpr ⟨Submodule.add_mem _ (hm false) (hm true),
    vec_off l _ (by decide)⟩

end LogRank.Gap
