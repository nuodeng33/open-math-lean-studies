import WindowWord
import LogRank.LiftSchedule

open LogRank LogRank.Jet LogRank.Square LogRank.NilTest LogRank.Compression Matrix
open scoped Classical
noncomputable section
namespace OrderWindow
namespace Refit
variable {Z X : Type} {d k n : ℕ}

/-- First letter repeated n times and the original word. -/
def prependCopies (n : ℕ) : List Z → List Z
  | [] => []
  | a :: w => List.replicate n a ++ (a :: w)

theorem prefix_drop (n : ℕ) (l : List Z) : (prependCopies n l).drop n = l := by
  cases l with
  | nil => simp [prependCopies]
  | cons a l =>
    simp [prependCopies]

def raiseKey (n : ℕ) (h : n ≤ d) (w : Key Z d) : Key Z (d+d) :=
  ⟨prependCopies n w.val, by
    have hw := w.property
    cases he : w.val with
    | nil => simp [prependCopies]
    | cons a l =>
      rw [he] at hw
      rw [prependCopies, List.length_append,List.length_replicate]
      exact Nat.add_le_add h hw⟩

theorem raise_injective (h : n ≤ d) :
    Function.Injective (raiseKey (Z := Z) n h) := by
  intro v w e
  have h' := congrArg (fun u : Key Z (d+d) => u.val.drop n) e
  exact Subtype.ext (by simpa only [raiseKey,prefix_drop] using h')

/-- Only the first letter is used. In particular, signed ternary entries suffice. -/
def Ternary (v : Z → ℝ) := ∀ a, v a = 0 ∨ v a = 1 ∨ v a = -1

theorem prefix_same {v : Z → ℝ} (hv : Ternary v) (k : ℕ) (l : List Z) :
    ((prependCopies (2*k) l).map v).prod = (l.map v).prod := by
  cases l with
  | nil => rfl
  | cons a l =>
    rw [prependCopies, List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,
        List.map_cons,List.prod_cons]
    rcases hv a with ha|ha|ha
    · simp [ha]
    · simp [ha]
    · simp [ha,pow_mul]

theorem evaluate {v : Z → ℝ} (hv : Ternary v) (h : 2*k ≤ d) (w : Key Z d) :
    Jet.eval v (raiseKey (2*k) h w) = Jet.eval v w :=
  prefix_same hv _ _

theorem prefix_lower (h : 2*k ≤ d) {w : Key Z d} (hw : w ≠ empty Z d) :
    2*k+1 ≤ (raiseKey (2*k) h w).val.length := by
  change _ ≤ (prependCopies (2*k) w.val).length
  cases e : w.val with
  | nil => exact False.elim (hw (Subtype.ext e))
  | cons a l => simp [prependCopies]

variable [Fintype Z]

def stretch (h : 2*k ≤ d) (R : ℝ) (u : Key Z d → ℝ) (w : Key Z d) :=
  (R^(raiseKey (2*k) h w).val.length)⁻¹ * u w

def liftedFit (h : 2*k ≤ d) (R : ℝ) (u : Key Z d → ℝ) : Key Z (d+d) → ℝ :=
  Function.extend (raiseKey (2*k) h) (stretch h R u) 0

theorem exact_fit (h : 2*k ≤ d) {R : ℝ} (hR : 1 ≤ R)
    (u : Key Z d → ℝ) {v : Z → ℝ} (hv : Ternary v) :
    Jet.eval (R • v) ⬝ᵥ liftedFit h R u = Jet.eval v ⬝ᵥ u := by
  rw [liftedFit, dotProduct_extend_zero (raise_injective h),dotProduct,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  have h0 : R ≠ 0 := ne_of_gt (zero_lt_one.trans_le hR)
  simp only [Function.comp_apply,eval_scaled,evaluate hv,stretch]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]

theorem stretch_en (h : 2*k ≤ d) (R : ℝ) (u : Key Z d → ℝ) :
    en (liftedFit h R u) = en (stretch h R u) := by
  rw [en,liftedFit,extend_zero_dotProduct (raise_injective h)]
  simp only [Function.comp_def, (raise_injective h).extend_apply]
  rfl

end Refit

end OrderWindow
end
