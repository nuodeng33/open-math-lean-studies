module

public import LogRank.HorizonCost
public import LogRank.HorizonRecover
public import LogRank.HorizonPass
public import LogRank.GradeNormalize

/-! Convert a shorter list of splits to the tested orders required for refitting. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Horizon

open Grade
open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a : ℕ}
set_option exponentiation.threshold 70000


theorem observe {f : X → Y → Key Z d → ℝ} {a : X → Y → ℝ}
    {e : Morph w G z u z' d} (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v)
    (hb : b = v^k) (hd : d+d+1 ≤ b)
    (ht : Clean e (fun x y => testColumn (f x y) (a x y)) U (2*(k:ℝ)) (cap k+1) b)
    (x : X) (y : Y) (hy : y ∈ U x) :
    let p := damp V d ((v:ℝ)^28) *ᵥ e.op *ᵥ f x y
    Screen u G (((v:ℝ)^28) • z') x (concat p p + a x y • p) k ((v:ℝ)^28) (target b) := by
  intro p s _ hs hneed H hh hp
  have hk' := (Horizon.scale hk hv hb).1
  have h₀ : 0 < (v:ℝ)^28 := lt_of_lt_of_le (by positivity) hk'
  have he (i) : (damp V d ((v:ℝ)^28) * H).col i ∈ pos u G z' x :=
    damp_pos _ _ _ _ h₀.ne' (hp i)
  have ha : (s:ℝ) ≤ (v:ℝ)^28 := le_trans (by exact_mod_cast hs) hk'
  have h := ht x y hy _ hk' H hh he s (threshold hv hb hneed) ha
  simp only [testColumn,Square.scalarColumn_measure,e.read,e.quad,
    scale_read,mulVec_add,mulVec_smul,scale_concat] at h
  rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos (normPrice_pos _)),← mul_assoc] at h
  exact h.trans (mul_le_mul (horizon_fee hk hv hb hd)
    (le_add_of_nonneg_left zero_le_one) (Angle.mass_nn H) (sq_nonneg _))

end LogRank.Horizon
