import ParityValData
import Mathlib.Analysis.Real.Hyperreal
/-! Finite-word obstructions. The radius may depend on the discrete word(s),
but never on the real scalar z or real intersection point. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open Filter
open scoped Topology

def CutCriterion (A : ℝ→ℝ) : Prop :=
  ∀ (ℓ:ℕ) [Fact ℓ.Prime] (G E U V:ℤ) (p q:ℕ→ℤ) (n:ℕ), WordData ℓ G E U V p q → 0<n →
   ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ∀ (z:ℝ) (x y:Vec ℝ),
    OnCut (slope ℝ G E U V) x → OnCut (slope ℝ G E U V) y → x.1=1 → y.1=1 →
    OnCut (slope ℝ G E U V) (walk z (A η) G E p q x n) →
    OnCut (slope ℝ G E U V) (walk z (A η) G E p q y n) → x=y

def LoopCriterion (A:ℝ→ℝ) : Prop :=
  ∀ (ℓ:ℕ) [Fact ℓ.Prime] (D G E U V:ℤ) (p q p' q':ℕ→ℤ) (n m:ℕ),
 WordData ℓ G E U V p q → WordData ℓ G E U V p' q' → 2≤n → 2≤m → D≠0 →
 (∀j, D ∣ p j - G ∧ D ∣ q j) → (∀j, D ∣ p' j - G ∧ D ∣ q' j) →
 p 1=p' 1 → q 1=q' 1 → (((q 0-q' 0)/D:ℤ) : ZMod ℓ)≠0 →
 ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ∀(z:ℝ)(x:Vec ℝ),
   hit (G:ℝ) E (p 0-p' 0:ℤ) (q 0-q' 0:ℤ) x=0 →
   OnCut (slope ℝ G E U V) x → x.1=1 → Returns z (A η) G E p q x n →
   Returns z (A η) G E p' q' x m → False

end MAIS.CoinLine.Parity.Val
