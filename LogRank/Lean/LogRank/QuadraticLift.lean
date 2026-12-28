module

public import LogRank.IterateProbes

/-! Lift a scalar quadratic identity through every change of alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


def normPrice (d : ℕ) := 2*((d:ℝ)+2)

theorem normPrice_pos (d : ℕ) : 0 < normPrice d := by unfold normPrice; positivity

def testColumn (f : Key Z d → ℝ) (a : ℝ) : Matrix (Key Z d) Unit ℝ :=
  (normPrice d)⁻¹ • Square.scalarColumn (concat f f + a • f)

theorem testColumn_mass {f : Key Z d → ℝ} {a : ℝ} (hf : en f ≤ 1) (ha : |a| ≤ 1) :
    Angle.mass (testColumn f a) ≤ 1 := by
  apply Square.normalize_quadratic hf ha (normPrice_pos d)
  have hn : 1 ≤ normPrice d := by unfold normPrice; linarith [Nat.cast_nonneg (α := ℝ) d]
  exact le_self_pow₀ hn (by decide : 2 ≠ 0)

def ceilingCost (d : ℕ) := normPrice d ^ 2 * stepConst d d

theorem lift_test {f : X → Y → Key Z d → ℝ} {a : X → Y → ℝ}
    {e : Extension z z' d} (hb : 2 ≤ b) (hm : ceilingCost d ≤ b)
    (ht : Tested e (fun x y => testColumn (f x y) (a x y)) U d b)
    (x : X) (y : Y) (hy : y ∈ U x) (hk : 2*k ≤ d) :
    Square.Monitored z' x (concat (e.op *ᵥ f x y) (e.op *ᵥ f x y) +
      a x y • (e.op *ᵥ f x y)) k (precision b) := by
  apply Square.monitored_of_scalar z' x (normPrice_pos d)
    (u := charge d d b) (metric_charge hb hm)
  intro s _ hs H hh hp
  have h := ht x y hy H hh hp (s+s) (by omega)
  simp only [testColumn,Square.scalarColumn_measure,e.read,e.quad] at h
  rwa [Square.scalarColumn_measure]

end LogRank.Rounds
