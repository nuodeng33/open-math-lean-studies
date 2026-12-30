import KSFullStalkAll

namespace KSBar
open KSUnary Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

abbrev Basis := Σ n : ℕ, Fin (n+1) → Δ
abbrev Group (M : Type) [AddCommGroup M] := Basis →₀ M

def segment (n : ℕ) (w : Word) : Basis := ⟨n,fun i => w i⟩

def read (x : Basis) : Word :=
  fun i => if h : i ≤ x.1 then x.2 ⟨i,Nat.lt_succ_of_le h⟩ else 0

theorem during (n : ℕ) (w : Word) (i : ℕ) (h : i ≤ n) :
    read (segment n w) i = w i := by
  change (if _e : i ≤ n then w i else 0) = _
  rw [dite_eq_left h]

theorem reconstruct (x : Basis) : segment x.1 (read x) = x := by
  obtain ⟨n,s⟩ := x
  apply congrArg (Sigma.mk n)
  funext i
  have h : (i:ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
  exact dite_eq_left h

def atom (n : ℕ) (w : Word) : M →+ Group M :=
  Finsupp.singleAddHom (segment n w)

theorem respects (n : ℕ) (w t : Word) (h : ∀ i, i≤n → w i=t i) :
    atom (M:=M) n w = atom n t := by
  apply congrArg Finsupp.singleAddHom
  apply congrArg (Sigma.mk n)
  exact funext fun i => h i (Nat.le_of_lt_succ i.isLt)

end
end KSBar