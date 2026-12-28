module

public import LogRank.VolumeObstruction

/-! Unnormalized real Walsh transform. The coordinates use the same
signs and bit strings as the word tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

def plus (x y : Bits n) : Bits n := fun i => x i ^^ y i

theorem cancel (x y : Bits n) : plus x (plus x y) = y := by
  funext i
  simp [plus]

def shift (x : Bits n) : Equiv.Perm (Bits n) := ⟨plus x,plus x,cancel x,cancel x⟩

theorem symm (x y : Bits n) : character x y = character y x := by
  simp [character,phase,Bool.and_comm]

theorem add_char (x y z : Bits n) :
    character (plus x y) z = character x z * character y z := by
  simp only [character,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold plus phase
  cases x i <;> cases y i <;> cases z i <;> norm_num

theorem char_add (x y z : Bits n) :
    character x (plus y z) = character x y * character x z := by
  rw [symm,add_char,symm y x,symm z x]

def digit (i : Fin n) : Bits n := fun j => decide (j=i)

theorem char_bit (i : Fin n) (x : Bits n) :
    character (digit i) x = if x i then -1 else 1 := by
  unfold character
  rw [prod_eq_single i]
  · simp [digit,phase]
  · intro j _ hj
    simp [digit,hj,phase]
  simp

theorem char_zero (x : Bits n) : character (fun _ => false) x = 1 := by
  simp [character,phase]

theorem square (n : ℕ) : walsh n * walsh n = ((2:ℝ)^n) • 1 := by
  have hn : (walsh n)ᵀ = walsh n := by
    ext i j
    exact symm j i
  simpa only [hn] using walsh_gram n

def W (u : Bits n → ℝ) := walsh n *ᵥ u
def values (h : Bits n → Bool) : Bits n → ℝ := fun x => if h x then 1 else 0
def liftZ (c : Bits n → ℤ) : Bits n → ℝ := fun x => c x

theorem expand (u : Bits n → ℝ) (x : Bits n) :
    W u x = ∑ y, character x y * u y := rfl

theorem invert (u : Bits n → ℝ) : W (W u) = ((2:ℝ)^n) • u := by
  rw [W,W,mulVec_mulVec,square,smul_mulVec,one_mulVec]

theorem scale (u : Bits n → ℝ) (a : ℝ) : W (a • u) = a • W u := by
  rw [W,W,mulVec_smul]

end LogRank.Walsh
