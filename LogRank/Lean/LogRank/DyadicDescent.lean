module

public import LogRank.DyadicQuota

/-! Dimension descent for repeated-label recovery. A separating
family cannot meet both budgets on every dyadic scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Compression

open Finset Matrix Angle Real
variable {I J X Y Z H L : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype H] [Fintype L] {A B C D P Q : Matrix I I ℝ} {M : Matrix I J ℝ}
    {a b t s d r : ℝ} {g n m : ℕ}


variable {v : X → I → ℝ} {w : X → J → ℝ} {e ε : ℝ} {k : ℕ}

theorem Sketch.enlarge (h : Sketch v d e) (he : e ≤ ε) : Sketch v d ε := by
  obtain ⟨B,hb,hv⟩ := h
  exact ⟨B,hb,hv.trans (mul_le_mul_of_nonneg_left he (by positivity))⟩

def stage (v : X → I → ℝ) (w : X → J → ℝ) (b : ℝ) (p : ℕ) :=
  Recovery (sideBySide v w (256*p)) (1/b^(22*p)) (2/2^p)

def ambient (I J : Type) [Fintype I] [Fintype J] : ℝ :=
  (Fintype.card I : ℝ) * (Fintype.card J : ℝ)

variable [Nonempty X]

omit [Fintype X] in
theorem ambient_positive (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1) :
    0 < ambient I J := by
  have he (I : Type) [Fintype I] (v : X → I → ℝ) (h : ∀ i, en (v i) = 1) :
      (0:ℝ) < Fintype.card I := by
    by_cases hI : Nonempty I
    · positivity
    have : IsEmpty I := not_nonempty_iff.mp hI
    obtain ⟨x⟩ := ‹Nonempty X›
    simpa [en,dotProduct] using h x
  exact mul_pos (he _ v hv) (he _ w hw)

theorem descent (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (hb : 2 ≤ b) (hs : ∀ j < k, stage v w b (replication n j)) :
    Sketch (sideBySide v w (256*replication n k)) (quota (ambient I J) b n k) (tolerance n k) := by
  induction k with
  | zero =>
    rw [quota_initial]
    have h := Sketch.start (sideBySide v w (256*replication n 0))
    have hc : (Fintype.card (Slots I J (256*replication n 0)):ℝ) =
        (ambient I J)^(256*n) := by
      simp [Slots,replication,ambient,mul_pow]
    rw [← hc]
    exact h.enlarge (by unfold tolerance; positivity)
  | succ j ih =>
    have h0 := ih (fun i hi => hs i (by omega))
    have hp : 0 < b := by linarith
    have hn := h0.next hv hw (hs j (by omega)) (quota_positive (ambient_positive hv hw) hp n j)
      (by positivity : 0 < 1/b^replication n j)
    rw [quota_change _ _ _ _ hp] at hn
    rw [replication_add,Nat.mul_add]
    exact hn.enlarge (tolerance_step n j hb)

theorem missing_scale (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (hb : 8 ≤ b) (hk : 0 < k) (hn : 5*k+3 ≤ n)
    (hd : (ambient I J)^256 ≤ b^(9*k)) :
    ∃ j < k, ¬stage v w b (replication n j) := by
  by_contra! hs
  have hh := (descent hv hw (by linarith : 2 ≤ b) hs).lower (pair_unit hv hw)
  linarith only [hh,quota_final hb (by omega : 0 < n) hk hd,tolerance_final hn]

end LogRank.Compression
