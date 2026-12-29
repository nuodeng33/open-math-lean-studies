module

public import RankCompetition.TR05.JetTerminalScalarData

/-!
Ordered bands of scalar degrees and the direct-coordinate equations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Scalar

variable {N u k L : ℕ}

theorem base_zero : base u k 0 = 0 := by
  simp [base,shift]

theorem base_upper (u k j : ℕ) : base u k j ≤ j*k-1 :=
  Nat.div_mul_le_self _ _

theorem base_lower (hu : 1 ≤ u) (k j : ℕ) : j*k ≤ base u k j + u := by
  have h := (Nat.div_lt_iff_lt_mul hu).mp
    (Nat.lt_succ_self ((j*k-1)/u))
  rw [Nat.succ_mul] at h
  unfold base shift
  omega

theorem shift_increases (hu : 1 ≤ u) (hk : u < k) (j : ℕ) :
    shift u k j + 1 ≤ shift u k (j+1) := by
  apply (Nat.le_div_iff_mul_le hu).mpr
  rw [Nat.succ_mul,Nat.succ_mul]
  have hb : shift u k j * u ≤ j*k-1 := base_upper u k j
  omega

theorem base_step (hu : 1 ≤ u) (hk : u < k) (j : ℕ) :
    base u k j + u ≤ base u k (j+1) := by
  have h := Nat.mul_le_mul_right u (shift_increases hu hk j)
  rw [Nat.succ_mul] at h
  exact h

theorem shift_ne (hu : 1 ≤ u) (hk : u < k) {j : ℕ} (hj : j ≠ 0) :
    shift u k j ≠ 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  exact ne_of_gt ((Nat.succ_pos (shift u k i)).trans_le (shift_increases hu hk i))

/-- The first position of a band is one before the multiple of k.
This shift puts the separate scalar just outside the first band. -/
def Band (k j n : ℕ) : Prop := j*k ≤ n+1 ∧ n+1 < (j+1)*k

theorem band_div (hk : 0 < k) (n : ℕ) : Band k ((n+1)/k) n := by
  refine ⟨Nat.div_mul_le_self _ _,?_⟩
  exact (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)

theorem Band.step {j n : ℕ} (h : Band k j n) : Band k (j+1) (n+k) := by
  unfold Band at h ⊢
  rw [Nat.succ_mul] at h
  rw [Nat.succ_mul (j+1),Nat.succ_mul]
  omega

theorem Band.label {j n : ℕ} (h : Band k j n) (hn : n < N*u)
    (hm : N*u+1 ≤ k*L) : j < L := by
  by_contra! hl
  have := Nat.mul_le_mul_right k hl
  rw [Nat.mul_comm k L] at hm
  exact (not_lt_of_ge (this.trans h.1)) (by omega)

theorem Band.origin {j n : ℕ} (h : Band k j n) (u : ℕ) : base u k j ≤ n :=
  (base_upper u k j).trans (by have := h.1; omega)

/-- No equation is needed at the reserved row. -/
def Equations (N u k L : ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ j i : ℕ, j < L → base u k j < N*u → i < k → (j ≠ 0 ∨ i+1 < k) →
    F (base u k j + i) + (if i+1 < u then F (base u k j + i+k) else 0) = 0

end RankCompetition.TR05.Jet.Terminal.Scalar
