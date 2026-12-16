import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Prod
/-! Appendix B.2 after taking dot products with g_F and e.
The functions p and q record integer dot products in chronological order
and ignore the phase after the indicated finite length. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
variable {K : Type} [Field K]

abbrev Vec (K : Type) := K × K × K

def step (z t : K) (G E p q : ℤ) (x : Vec K) : Vec K :=
  (z*x.1+t*((p:K)*x.2.1/(G:K)+(q:K)*x.2.2/(E:K)),
    x.2.1+(p:K)*x.1,x.2.2+(q:K)*x.1)

def walk (z t : K) (G E : ℤ) (p q : ℕ → ℤ) (x : Vec K) : ℕ → Vec K
  | 0 => x
  | n+1 => step z t G E (p n) (q n) (walk z t G E p q x n)

def OnCut (d : K) (x : Vec K) : Prop := x.2.1=d*x.2.2

def Returns (z t : K) (G E : ℤ) (p q : ℕ → ℤ) (x : Vec K) (n : ℕ) : Prop :=
  ∃ r : K, walk z t G E p q x n = r • x

end MAIS.CoinLine.Parity.Val
