module

public import LogRank.SlalomError

/-! Asymmetric descent for a family of contraction tests on ordered words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L X : Type} [Fintype H] [Fintype L] [Fintype X] [Nonempty X]
    {v : X → H → ℝ} {w : X → L → ℝ} {b : ℝ} {p q k j l : ℕ}

def power (v : X → H → ℝ) (l p : ℕ) (i : X) := mono (v i) (l*p)

def Stage (v : X → H → ℝ) (w : X → L → ℝ) (l : ℕ) (b : ℝ) (p : ℕ) : Prop :=
  Acts (power v l p) (power w l p) (2/2^p) (1/b^(22*p))

omit [Fintype X] [Nonempty X] in
theorem power_unit (hw : ∀ i, en (w i) = 1) (l p : ℕ) (i : X) :
    en (power w l p i) = 1 := by
  rw [power, en_mono, hw, one_pow]

theorem descent (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (hb : 2 ≤ b) (hk : 0 < k)
    (hinit : Sketch (power w l p) (allowance b p q) (1/2^p))
    (hjq : j ≤ q)
    (hm : ∀ i < j, Sketch (power v l (p*k^i)) (b^(k*(p*k^i))) (1/2^(p*k^i)))
    (hs : ∀ i < j, Stage v w l b (p*k^i)) :
    Sketch (power w l (p*k^j)) (allowance b (p*k^j) (q-j)) (tolerance p k j) := by
  have hb₀ : 0 < b := by linarith
  induction j with
  | zero =>
    rw [pow_zero, Nat.mul_one, Nat.sub_zero]
    simpa [tolerance] using hinit
  | succ j ih =>
    have hi := ih (by omega) (fun i h => hm i (by omega)) (fun i h => hs i (by omega))
    let n := p*k^j
    have hn : p ≤ n := Nat.le_mul_of_pos_right p (by positivity)
    have hnext := power_step hv hw (hs j (by omega)) (hm j (by omega)) hi
      (allowance_pos hb₀ _ _) (by positivity : 0 < 1/b^n)
      (by positivity : 0 < 1/b^(8*n)) (by positivity : 0 < 1/b^n) k
    have hprice := charge (by linarith only [hb] : 1 ≤ b) hk n (q-(j+1))
    rw [show q-(j+1)+1 = q-j by omega] at hprice
    have hh := grow hnext hprice (tolerance_step hb hn k j)
    unfold power
    rw [pow_succ, ← Nat.mul_assoc p, ← Nat.mul_assoc l]
    exact hh

theorem obstruction (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (hb : 2 ≤ b) (hk : 0 < k) (hp : (k+6)*q+4 ≤ p)
    (hinit : Sketch (power w l p) (allowance b p q) (1/2^p))
    (hm : ∀ i < q, Sketch (power v l (p*k^i)) (b^(k*(p*k^i))) (1/2^(p*k^i)))
    (hs : ∀ i < q, Stage v w l b (p*k^i)) : False := by
  have hh := (descent hv hw hb hk hinit (le_refl q) hm hs).lower (power_unit hw l _)
  rw [Nat.sub_self] at hh
  have hl : 4 ≤ p*k^q := le_trans (by omega : 4 ≤ p) (Nat.le_mul_of_pos_right _ (by positivity))
  linarith only [hh, final_mass hb hl, final_error hp]

end LogRank.Slalom
