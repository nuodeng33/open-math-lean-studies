module

public import LogRank.ForkPower
public import LogRank.ForkBound

/-! Propagation through one binary polarization split, allowing a common entropy baseline. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open LogRank.Spread
variable {A B C D I J G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype G] [AddCommGroup G]
variable {u b t a e l m : ℝ} {n k : ℕ}

def Regular (p : Law G) (n : ℕ) (b a e : ℝ) : Prop :=
  ∀ j ≤ n, H (doubled p j)-b ≤ a*e ∧
    ∀ v : Law G, R v v = 0 → a*(Fork.loss (doubled p j) v-b) ≤ H v-b

theorem Regular.left {p : Law G} (h : Regular p (n+1) b a e) :
    Regular (plus p p) n b a e := by
  intro j hj
  rw [doubled_shift]
  exact h (j+1) (by omega)

theorem Regular.right {p : Law G} (h : Regular p (n+1) b a e) :
    Regular p n b a e := fun j hj => h j (by omega)

def rate (n : ℕ) : ℝ := 3084 / (3084 + (n:ℝ))

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate;positivity

theorem rate_step (n : ℕ) : (3084 + rate n) * rate (n+1) = 3084 * rate n := by
  unfold rate
  rw [Nat.cast_succ]
  have := Nat.cast_nonneg (α := ℝ) n
  field_simp
  ring

theorem propagate {H D L R E : ℝ} (hs : L+R = 2*D+E) (hr : R-b ≤ e+1542*E)
    (he : 0 ≤ e) (hl : L-b ≤ rate n*(2*H-D-b)+e)
    (hd : R-b ≤ rate n*(D-b)+e) :
    D-b ≤ rate (n+1)*(H-b)+e := by
  have ht := rate_pos n
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 3084 + rate n)
  rw [mul_add (3084+rate n),← mul_assoc (3084+rate n),rate_step]
  linarith only [hs,hr,hl,hd,mul_nonneg ht.le he]

end LogRank.Fork
