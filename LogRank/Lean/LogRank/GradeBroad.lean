module

public import LogRank.GradeBasic

/-! The moment subspace remembers only words within the weight budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}


def Low (w : Z → ℕ) (G : ℕ) (u : Key Z d → ℝ) :=
  ∀ a, G < wt w a → u a = 0

def low (w : Z → ℕ) (G : ℕ) (u : Key Z d → ℝ) (a : Key Z d) : ℝ :=
  if wt w a ≤ G then u a else 0

def broad (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X) :
    Angle.Functions (Key Z d) where
  carrier := {v | ∃ u ∈ space z x, ∀ a, wt w a ≤ G → v a = u a}
  zero_mem' := ⟨0,Submodule.zero_mem _,fun _ _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    exact ⟨u+v,Submodule.add_mem _ hu hv,fun a ha => congrArg₂ (· + ·) (he a ha) (hf a ha)⟩
  smul_mem' := by
    rintro c _ ⟨u,hu,he⟩
    exact ⟨c • u,Submodule.smul_mem _ _ hu,fun a ha => congrArg (c • ·) (he a ha)⟩

variable (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)

def pos : Angle.Functions (Key Z d) where
  carrier := {v | v ∈ broad w G z x ∧ v (empty Z d) = 0}
  zero_mem' := ⟨Submodule.zero_mem _,rfl⟩
  add_mem' := by
    rintro _ _ ⟨hu,he⟩ ⟨hv,hf⟩
    exact ⟨Submodule.add_mem _ hu hv,by rw [Pi.add_apply,he,hf,add_zero]⟩
  smul_mem' := by
    rintro c _ ⟨hu,he⟩
    exact ⟨Submodule.smul_mem _ _ hu,by rw [Pi.smul_apply,he,smul_zero]⟩

theorem low_low (v : Key Z d → ℝ) : Low w G (low w G v) := by
  intro a ha
  rw [low,ite_eq_right ha.not_ge]

theorem low_eq (v : Key Z d → ℝ) {a : Key Z d} (ha : wt w a ≤ G) :
    low w G v a = v a := ite_eq_left ha

theorem space_le : space (d := d) z x ≤ broad w G z x :=
  fun v hv => ⟨v,hv,fun _ _ => rfl⟩

theorem broad_high {v : Key Z d → ℝ} (h : ∀ a, wt w a ≤ G → v a = 0) :
    v ∈ broad w G z x := ⟨0,Submodule.zero_mem _,h⟩

theorem pos_mem {v : Key Z d → ℝ} : v ∈ pos w G z x ↔
    v ∈ broad w G z x ∧ v (empty Z d) = 0 := Iff.rfl

theorem pos_mono (h : B ≤ G) : pos (d := d) w G z x ≤ pos w B z x := by
  rintro v ⟨⟨u,hu,he⟩,h0⟩
  exact ⟨⟨u,hu,fun a ha => he a (ha.trans h)⟩,h0⟩

variable [Fintype Z]

theorem low_short (v : Key Z d → ℝ) : low w G v ⬝ᵥ low w G v ≤ v ⬝ᵥ v := by
  apply sum_le_sum
  intro a _
  by_cases ha : wt w a ≤ G
  · rw [low_eq w G v ha]
  rw [low,ite_eq_right ha,mul_zero]
  exact mul_self_nonneg _

end LogRank.Grade
