module

public import LogRank.IrisLetters
public import LogRank.IrisRead
public import LogRank.BrookSplitMarks

/-! Exact square at the terminal chart for two independent rotations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {Z : Type} [Fintype Z] {d k : ℕ} {U V : Op Z d} {g : Coef Z d}
    {α r ε : ℝ}

abbrev Axis (Z : Type) (d : ℕ) := Key Z d ⊕ Key Z d

def field (g : Coef Z d) (r : ℝ) (U V : Op Z d) (w v : Axis Z d → ℝ) :
    FieldOf (Axis Z d) :=
  picture (product U V) d r w v (letters U V) (pair₁ g)

def slot (g : Coef Z d) (r : ℝ) (U V : Op Z d) (w v : Axis Z d → ℝ)
    (u : Coef Z d) : FieldOf (Axis Z d) :=
  moved d (pair₁ g) r (letters U V) (product U V) w v (lin (letterWord 1) u)

theorem field_within (hg : DegreeLE g k) (r : ℝ) (U V : Op Z d) (w v : Axis Z d → ℝ) :
    Within k (field g r U V w v) :=
  showAt_pair₁_chart hg (letters_deep U V) _ _ _ _ _

theorem slot_within (hg : DegreeLE g k) (r : ℝ) (U V : Op Z d) (w v : Axis Z d → ℝ)
    (u : Coef Z d) : Within (k-1) (slot g r U V w v u) := by
  rw [slot,moved_show]
  have hu := lin_deep (letterWord_deep (1 : Op Z d)) u
  apply showAt_pair₁_grade hg (((letters_deep U V).chart_pos _ _ _).tone r v)
  rw [pow_one]
  exact hu

variable {U₀ U₁ : Op Z (k+k)} {f : Coef Z (k+k)}

theorem terminal (hf : DegreeLE f k) (hd : 0 < k+k)
    (hu : U₀ * U₀ᵀ = 1) (hv : U₁ * U₁ᵀ = 1)
    (r : ℝ) (v : Axis Z (k+k) → ℝ) :
    let one : Axis Z (k+k) → ℝ := fun _ => 1
    field (concat f f) r U₀ U₁ one v =
      field f r U₀ U₁ one v * field f r U₀ U₁ one v := by
  let x := letters U₀ U₁
  let M := product U₀ U₁
  have hh := letters_deep U₀ U₁
  have ht : pathArg M (k+k) (left Z k ∘ x) (right Z k ∘ x) (fun _ => 1) =
      split Z k ∘ x :=
    (path_terminal hh.word_left hh.word_right hd (positive₂_pow Z k) M).trans
      (letters_split hu hv).symm
  have h := showAt_path_diagonal hf hh hd (product_law hu hv) (fun _ => 1) v r
  rw [ht,showAt_path_output hf] at h
  exact h

end LogRank.Iris
