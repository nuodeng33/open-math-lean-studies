module

public import LogRank.LayersSupport
public import LogRank.LayersBasis

/-! The price can be paid on a nonempty support within the two actual product spaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
open LogRank.Halo
variable {X Y I J : Type} {n d r k : ℕ} {f : X → Y → Bool}
variable {U V : Submodule ℝ (X → ℝ)}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

def rate (r d : ℕ) : ℝ := (volume r (d+1):ℝ) / volume r d

theorem rate_pos (r d : ℕ) : 0 < rate r d := by
  unfold rate
  exact div_pos (by exact_mod_cast volume_pos _ _) (by exact_mod_cast volume_pos _ _)

theorem degree_cover (f : X → Y → Bool) (d : ℕ) : covers f (degree f (d+1)) (degree f d) :=
  fun _ hv y => degree_step hv y

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

omit [Fintype Y] in
theorem degree_pos (f : X → Y → Bool) (d : ℕ) : 0 < finrank ℝ (degree f d) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨x⟩ := ‹Nonempty X›
  let v := fun i => ∏ _ : Fin d, Paths.signed f i y
  have hv : v ∈ degree f d := Submodule.subset_span ⟨fun _ => y,rfl⟩
  have hn : v ≠ 0 := by
    intro h
    have hp := Angle.sign_square f x y
    have hx : v x ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by
      intro hz
      rw [hz] at hp
      norm_num at hp
    exact hx (congrFun h x)
  have hv' : (⟨v,hv⟩ : degree f d) ≠ 0 := fun hh => hn (congrArg Subtype.val hh)
  let _ := nontrivial_of_ne _ _ hv'
  exact Module.finrank_pos

omit [Nonempty X] in
theorem growth (hr : (commMatrix f).rank ≤ r) (d : ℕ) :
    (finrank ℝ (degree f (d+1)) : ℝ) ≤ rate r d * finrank ℝ (degree f d) := by
  unfold rate
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast volume_pos r d : (0:ℝ) < volume r d),
    mul_comm (volume r (d+1) : ℝ)]
  exact_mod_cast degree_ratio (Nat.succ_pos r) ((Paths.signed_rank f).trans (Nat.succ_le_succ hr)) d

def viable (f : X → Y → Bool) (d : ℕ) (a : ℝ) : Prop :=
  ∃ E O : Matrix X X ℝ, Halo.Joint f E O ∧
    (∀ j, E.col j ∈ degree f (d+1)) ∧ (∀ j, O.col j ∈ degree f d) ∧
    (∀ i, E i i ≤ a * O i i) ∧ ∃ i, 0 < O i i

theorem at_rate (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r)
    (h : rate r d ≤ a) : viable f d a := by
  exact support (degree_cover f d) (degree_pos f d)
    ((growth hr d).trans (mul_le_mul_of_nonneg_right h (by positivity)))

end LogRank.Layers
