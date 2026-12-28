import WindowCore
import Mathlib.Analysis.Complex.Basic

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

/-- One complex weight per block. The first one is fixed. -/
abbrev Profile (r : ℕ) := {x : Fin r → ℂ // ∀ i, i.val = 0 → x i = 1}

def freq {r : ℕ} (i : Fin r) : ℂ := 2^i.val

def signal {r : ℕ} (x : Profile r) (n : ℕ) : ℂ :=
  ∑ i : Fin r, x.val i * (freq i)^n

def Clears {r : ℕ} (x : Profile r) (g n : ℕ) : Prop :=
  ∀ k ≤ n, n < k+g → signal x k = 0

/-- N consecutive budgets, starting at parameter index b. -/
def good {r : ℕ} (g b N : ℕ) (x : Profile r) (i : Fin N) : Prop :=
  Clears x g (b+i.val)

instance (r : ℕ) : Nonempty (Profile r) := ⟨⟨fun _ => 1,fun _ _ => rfl⟩⟩

end SpectralMenu
end