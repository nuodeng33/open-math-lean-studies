module

public import LogRank.GapLower

/-! A normalized family supported on two constant-letter pairs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Gap

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square
abbrev W := Key Bool 2
def atom (i : Bool) : W := ⟨[i],by simp⟩
def doubleWord (i : Bool) : W := ⟨[i,i],by simp⟩
def coef (l : ℕ) (i : Bool) := if i then (amp l)⁻¹ / 2 else (1:ℝ)/2
def vector (l : ℕ) : W → ℝ :=
  Pi.single (doubleWord false) (coef l false) + Pi.single (doubleWord true) (coef l true)

theorem vec_value (l : ℕ) (i : Bool) : vector l (doubleWord i) = coef l i := by
  cases i <;> simp [vector,doubleWord]

theorem vec_off (l : ℕ) (x : W) (h : x.val.length ≠ 2) :
    vector l x = 0 := by
  have hv (i) : x ≠ doubleWord i := fun e => h (by rw [e]; rfl)
  simp [vector,hv]

theorem vec_dot (l : ℕ) (w : W → ℝ) :
    vector l ⬝ᵥ w = coef l false*w (doubleWord false)+coef l true*w (doubleWord true) := by
  simp [vector,add_dotProduct]

theorem vec_energy (l : ℕ) : en (vector l) = 1/4 + reg l/4 := by
  rw [en,vec_dot,vec_value,vec_value]
  simp only [coef,ite_true,Bool.false_eq_true,ite_false,reg]
  rw [← inv_pow]
  ring

theorem reg_small (l : ℕ) : reg l ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (amp_ge _))

theorem vec_small (l : ℕ) : en (vector l) ≤ 1 := by
  rw [vec_energy]
  linarith only [reg_small l]

end LogRank.Gap
