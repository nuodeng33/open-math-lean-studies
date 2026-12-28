import TurnBlock

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu
namespace Renewal


structure Modes (r : ℕ) where
  a : Fin r → ℂ
  nz : ∀ i, a i ≠ 0
  inj : Function.Injective a

variable {r : ℕ}

def read (F : Modes r) (x : Profile r) (n : ℕ) : ℂ :=
  ∑ i : Fin r, x.val i * (F.a i)^n

/-- A block of r-1 zeros following the reading indexed by n. -/
def Wins (F : Modes r) (x : Profile r) (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i < r → read F x (n+i) = 0

def Returns (F : Modes r) (d : ℕ) : Prop :=
  ∀ i k, (F.a i)^d = (F.a k)^d

end Renewal
end SpectralMenu
end
