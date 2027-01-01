module

public import LogRank.SlalomGenerate

/-! The asymmetric bound needs costs of the two lists, independently of ambient dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {X H L I : Type} [Fintype X] [Fintype H] [Fintype L] [Fintype I]
    {v : X → H → ℝ} {w : X → L → ℝ} {b E F l p q k : ℕ}

def Priced (v : X → H → ℝ) (l b E : ℕ) : Prop :=
  ∀ p, Sketch (power v l p) ((b:ℝ)^(E*(l*p))) (1/2^p)

theorem Priced.rank (hv : listRank v ≤ b^E) (l : ℕ) : Priced v l b E := by
  intro p
  have h := power_rank v (by exact_mod_cast hv : (listRank v : ℝ) ≤ (b:ℝ)^E) (l*p)
  rw [← pow_mul] at h
  exact h.enlarge (by positivity)

theorem Priced.model {M : Matrix H I ℝ} {x : X → I → ℝ} {s : ℝ}
    (hs : 0 < s) (he : ∀ i, M *ᵥ x i = v i) (hx : ∀ i, en (x i) ≤ s)
    (hc : 2 * Angle.mass M * s ≤ (b:ℝ)^E) (hl : 1 ≤ l) : Priced v l b E :=
  fun p => generated hs he hx hc hl p

theorem impossible_of_price [Nonempty X] (hv : ∀ i, en (v i) = 1)
    (hw : ∀ i, en (w i) = 1) (hb : 2 ≤ b) (hk : 0 < k)
    (hp : (k+6)*q+4 ≤ p) (hleft : Priced v l b E) (hright : Priced w l b F)
    (he : E*l ≤ k) (hf : F*l+1 ≤ q)
    (hs : ∀ i < q, Stage v w l b (p*k^i)) : False := by
  have hb₀ : 2 ≤ (b:ℝ) := by exact_mod_cast hb
  have hb₁ : 1 ≤ (b:ℝ) := by linarith
  refine obstruction hv hw hb₀ hk hp ?_ ?_ hs
  · refine grow (hright p) ?_ le_rfl
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    rw [hj, allowance_succ (zero_lt_one.trans_le hb₁), ← Nat.mul_assoc F]
    exact pow_le_pow_right₀ hb₁ (Nat.mul_le_mul_right _ (by omega))
  intro i _
  refine grow (hleft (p*k^i)) ?_ le_rfl
  rw [← Nat.mul_assoc E]
  exact pow_le_pow_right₀ hb₁ (Nat.mul_le_mul_right _ he)

end LogRank.Slalom
