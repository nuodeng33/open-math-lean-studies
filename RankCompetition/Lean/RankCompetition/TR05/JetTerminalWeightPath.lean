module

public import RankCompetition.TR05.JetTerminalWeightPowers

/-!
The polynomial deformation of the frame. For nonzero t each observed row
and each column is rescaled by a nonzero power of t.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter
open scoped Topology Classical

namespace RankCompetition.TR05.Jet.Terminal.Weight

variable {N u r k L : ℕ}

def deform (N n : ℕ) (p : Fin r → ℕ) (g : ℕ → Fin k → ℝ) (t : ℝ) :
    Option (Fin r) → ℕ → Fin k → ℝ
  | none => forward n g t
  | some a => backward N n (p a) g t

variable (P : Layout N (u-1)) (g : ℕ → Fin k → ℝ) (b : Fin L → ℕ)

def moving (t : ℝ) : Index N u → Fin k × Fin L → ℝ :=
  frame (N:=N) (u:=u) (deform N (P.len none) P.last g t) (g (N-1)) b

def degree : Index N u → ℕ
  | none => (N-1) + exponent (P.len none) (N-1)
  | some (none,s) => P.len none - 1 + s.val
  | some (some a,s) => P.last a - P.len none + s.val

theorem deform_zero :
    deform N (P.len none) P.last g 0 = initial (P.len none) P.last g := by
  funext a m
  cases a with
  | none => exact forward_zero g _ _
  | some a => exact backward_zero g (P.block a).2.2.2 _ _

theorem moving_zero (W : Option (Fin (u-1)) → ℕ → Fin k → ℝ) (e : Fin k → ℝ) :
    moving P (P.pack W e) b 0 = leading P W e b := by
  rw [moving, deform_zero, leading]

theorem continuous_moving : Continuous (moving P g b) := by
  refine continuous_pi fun z => continuous_pi fun i => ?_
  rcases z with _ | ⟨_ | a, s⟩
  · exact continuous_const
  · simp only [moving, frame, deform, forward]
    split <;> fun_prop
  · simp only [moving, frame, deform, backward]
    split_ifs <;> fun_prop

theorem rescale (hb : ∀ i, b i < N) (t : ℝ) (z : Index N u) (i : Fin k × Fin L) :
    t ^ degree P z * moving P g b t z i =
      t ^ b i.2 * observed P.gap (weighted (P.len none) g t) b z i := by
  rcases z with _ | ⟨_ | a, s⟩
  · simp only [degree, moving, frame, observed]
    by_cases h : b i.2 = N-1
    · rw [ite_eq_left h, ite_eq_left h, h, weighted, pow_add, mul_assoc]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  · simp only [degree, moving, frame, deform, observed]
    by_cases h : s.val ≤ b i.2
    · rw [ite_eq_left h, ite_eq_left h]
      exact forward_scale g (P.pos none) h t i.1
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  · simp only [degree, moving, frame, deform, observed]
    by_cases h : s.val ≤ b i.2
    · rw [ite_eq_left h, ite_eq_left h]
      have ha := P.block a
      exact backward_scale g ha.2.2.2 (ha.1.trans ha.2.1) h (hb i.2) t i.1
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]


end RankCompetition.TR05.Jet.Terminal.Weight
