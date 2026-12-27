module

public import RA18.MixtureOriginal
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Worst directions, normalized responses and a coordinate of strict excess. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder Filter Topology
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ} {i : Fin n} {F : Table n r}


/-- Each row test is treated as a line, so changing its length alone never changes
the success of a preassigned distribution. -/
def mass (x : Fin n → ℝ) (i : Fin n) := x i ^ 2 / sq x

def output (V : Frame n r) (x : Fin n → ℝ) := sq (Vᵀ *ᵥ x) / sq x

def bill (w x : Fin n → ℝ) := ∑ j, w j * x j ^ 2

def error (V : Frame n r) (w x : Fin n → ℝ) := sq (Vᵀ *ᵥ x) - bill w x

def Loads (F : Table n r) (p : Choice n r → ℝ) (i : Fin n) :=
  ∑ J, p J * mass (F.f J) i

def Pay (V : Frame n r) (F : Table n r) (p : Choice n r → ℝ) :=
  ∑ J, p J * output V (F.f J)

/-- The coefficients are relative. Any common rescaling may be chosen after seeing F. -/
def Works (V : Frame n r) (t : ℝ) (F : Table n r) (p : Choice n r → ℝ) : Prop :=
  (∀ J, 0 ≤ p J) ∧ (0 < ∑ J, p J) ∧ ∀ i, t * Loads F p i ≤ Pay V F p

def saddle (V : Frame n r) (w : Fin n → ℝ) (F : Table n r) : Prop :=
  ∀ J, error V w (F.f J) ≤ 0 ∧
    (error V w (F.f J) = 0 → principal V J.val w)

theorem table_at (hv : Vᵀ * V = 1) (hp : ∀ i, 0 < w i) (ho : Boundary V w) :
    ∃ F, saddle V w F := by
  have ha (J : Choice n r) :
      ∃ f : Fin n → ℝ, (∀ i ∉ J.val, f i = 0) ∧ f ≠ 0 ∧
        error V w f ≤ 0 ∧ (error V w f = 0 → principal V J.val w) := by
    by_cases h : principal V J.val w
    · obtain ⟨f,hf,hn,he⟩ := weak_test hv hp ho J
      exact ⟨f,hf,hn,sub_nonpos.mpr he,fun _ => h⟩
    unfold Decoder.principal at h
    push Not at h
    obtain ⟨f,hf,he⟩ := h
    have ht : error V w f < 0 := sub_neg.mpr he
    refine ⟨f,hf,?_,ht.le,fun h0 => (ht.ne h0).elim⟩
    intro hz
    simp [hz,sq] at he
  choose f h using ha
  exact ⟨⟨f,fun J => (h J).1,fun J => (h J).2.1⟩,fun J => (h J).2.2⟩

theorem hot (hv : Vᵀ * V = 1) (ht : (∑ i, w i) < (r:ℝ)) :
    ∃ i : Fin n, w i < sq (Vᵀ *ᵥ Pi.single i 1) := by
  by_contra! h
  have he : (∑ i : Fin n, sq (Vᵀ *ᵥ Pi.single i 1)) = (r:ℝ) := by
    calc
      _ = (V * Vᵀ).trace := by
        simp only [trace,diag_apply,sq,mulVec_single_one,col_apply,transpose_apply,
          Matrix.mul_apply,pow_two]
      _ = _ := by rw [trace_mul_comm,hv];simp
  exact ht.not_ge (he.symm.trans_le (sum_le_sum fun i _ => h i))

theorem pos_sq {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < sq x :=
  (sq_nonnegative x).lt_of_ne (Ne.symm (mt (sq_zero_iff x).mp hx))

end RA18.Weight.Mixture
