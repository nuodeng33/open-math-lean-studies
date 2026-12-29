module

public import LogRank.BoardExcess

/-! Test whether the effect of changing one input depends on the three others. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Switchboard

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s a b c d h k n r : ℕ}


abbrev Test (s : ℕ) (X : Type) := Row s X × Fin 4 × X

def axis (x₀ : X) (i : Fin 4) (x : X) : Fin 4 → X := Function.update (fun _ => x₀) i x

def mixed (s : ℕ) (x₀ : X) : (Row s X → ℝ) →ₗ[ℝ] (Test s X → ℝ) where
  toFun w p :=
    w (p.1.1,Function.update p.1.2 p.2.1 p.2.2) -
    w (p.1.1,Function.update p.1.2 p.2.1 x₀) -
    (w (p.1.1,axis x₀ p.2.1 p.2.2) - w (p.1.1,fun _ => x₀))
  map_add' u v := by ext; simp only [Pi.add_apply]; ring
  map_smul' a u := by ext; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem five_bits (a b c d : Bool) :
    (if a then (1:ℝ) else 0) - (if b then 1 else 0) -
    ((if c then 1 else 0) - (if d then 1 else 0)) ∈ five := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [five]

theorem mixed_values (x₀ : X) (g : Row s X → B → Bool) (p : Test s X) (z : B) :
    answers (bitMatrix g) (mixed s x₀) p z ∈ five :=
  five_bits (g _ z) (g _ z) (g _ z) (g _ z)

theorem kills (x₀ : X) (f : X → Y → Bool) (z : Col s Y) :
    mixed s x₀ ((bitMatrix (board s f)).col z) = 0 := by
  funext p
  by_cases h : z.1 p.1.1 = p.2.1
  · simp [mixed,axis,board,h,Matrix.col]
    exact sub_eq_zero.mpr rfl
  simp [mixed,axis,board,Function.update_of_ne h,Matrix.col]
  exact sub_eq_zero.mpr rfl

variable {f : X → Y → Bool} {g : Row s X → B → Bool} {e : Col s Y → B}

def Extends (f : X → Y → Bool) (g : Row s X → B → Bool) (e : Col s Y → B) :=
  ∀ u v, g u (e v) = board s f u v

variable [Fintype X] [Fintype Y] [Fintype B]

theorem Extends.count (he : Extends f g e) (x₀ : X)
    (hr : (bitMatrix g).rank ≤ (bitMatrix (board s f)).rank + a) :
    Fintype.card (Set.range (answers (bitMatrix g) (mixed s x₀)).col) ≤ 5^a := by
  have hm : (bitMatrix g).submatrix id e = bitMatrix (board s f) := by ext; simp [he _ _]
  have ho (v) : (bitMatrix g).col (e v) = (bitMatrix (board s f)).col v :=
    congrArg (fun M => M.col v) hm
  have h := excess (bitMatrix g) e (mixed s x₀) (fun v => by rw [ho]; exact kills _ _ _)
  rw [hm] at h
  exact (answer_codes _ (mixed_values x₀ g)).trans (Nat.pow_le_pow_right (by decide) (by omega))

end LogRank.Switchboard
