module

public import LogRank.LiftPoint

/-! Extracting all original moments from the new coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

def lifted (I : Type) [DecidableEq I] (b : ℕ) (ρ τ : ℝ) (x : Finset I) :=
  ρ • liftPoint b (nodes I τ x)

@[simp] theorem lifted_zero [DecidableEq I] (b : ℕ) (ρ τ : ℝ) :
    lifted I b ρ τ ∅ = 0 := by simp [lifted]

def lowerMoments (hd : 1 ≤ d) (ρ : ℝ) :
    (Key (Key I b) d → ℝ) →ₗ[ℝ] (Key I b → ℝ) where
  toFun v w := if w.val.length = 0 then v (empty _ _) else ρ⁻¹ * v ⟨[w],hd⟩
  map_add' u v := by funext w; simp only [Pi.add_apply]; split <;> ring
  map_smul' r v := by
    funext w
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    split <;> ring

theorem lower_eval (hd : 1 ≤ d) (hρ : ρ ≠ 0) (x : I → ℝ) :
    lowerMoments hd ρ (Jet.eval (ρ • liftPoint b x)) = Jet.eval x := by
  funext w
  change (if w.val.length = 0 then Jet.eval (ρ • liftPoint b x) (empty _ d)
    else ρ⁻¹ * Jet.eval (ρ • liftPoint b x) ⟨[w],hd⟩) = Jet.eval x w
  split
  · rename_i hw
    simp [Jet.eval,List.length_eq_zero_iff.mp hw,empty]
  rename_i hw
  simp [Jet.eval,liftPoint,hw,inv_mul_cancel_left₀ hρ]

variable [DecidableEq I]

theorem lower_mem (hd : 1 ≤ d) (hρ : ρ ≠ 0)
    {v : Key (Key I b) d → ℝ} (hv : v ∈ Jet.space (lifted I b ρ τ) ∅) :
    lowerMoments hd ρ v ∈ Jet.space (nodes I τ) ∅ := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x,rfl⟩ := hu
    simp only [lifted_zero,sub_zero]
    rw [lifted,lower_eval _ hρ]
    simpa only [nodes_empty,sub_zero] using eval_mem (d := b) (nodes I τ) ∅ x
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
  | smul a v _ hv => rw [map_smul]; exact Submodule.smul_mem _ a hv

end LogRank.NilTest
