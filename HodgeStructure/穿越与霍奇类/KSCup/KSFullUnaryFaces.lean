import KSFullPlaneEndpoint

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
open Finset

abbrev Word := ℕ → Δ

def addAll (a : Δ) (s : Word) : Word := fun n => s n + a
def advance (p : ℕ) (s : Word) : Word := fun k => s (p+k)
def omitAt (i : ℕ) (s : Word) : Word := fun k => s (if k < i then k else k+1)

variable {M : Type} [AddCommGroup M]

def order (p : ℕ) (f : Word → M) :=
  ∀ a b : Word, (∀ i, i ≤ p → a i=b i) → f a=f b

omit [AddCommGroup M] in
theorem skip {p : ℕ} {f : Word → M} (h : order p f) (s : Word) (i : ℕ) (e : p < i) :
    f (omitAt i s) = f s := by
  apply h
  intro k m
  exact congrArg s (ite_eq_left (lt_of_le_of_lt m e))

theorem reach (p i : ℕ) (s : Word) (m : i≤p) :
    advance p (omitAt i s) = advance (p+1) s := by
  funext k
  unfold advance omitAt
  rw [ite_eq_right (by omega),show p+k+1=p+1+k by omega]

theorem past (p i : ℕ) (s : Word) :
    advance p (omitAt (p+i) s) = omitAt i (advance p s) := by
  funext k
  simp [advance,omitAt]
  split <;> rfl

theorem head (p : ℕ) (s : Word) : omitAt 0 (advance p s) = advance (p+1) s := by
  funext k
  unfold advance omitAt
  rw [ite_eq_right (by omega)]
  exact congrArg s (show p+(k+1)=p+1+k by omega)

def delta (p : ℕ) (F : Word → M) (s : Word) : M :=
  ∑ i ∈ range (p+2), (-1:ℤ)^i • F (omitAt i s)

theorem deltaZero (F : Word → M) (s : Word) :
    delta 0 F s = F (omitAt 0 s) - F (omitAt 1 s) := by
  simp [delta,sum_range_succ,sub_eq_add_neg]

theorem deltaOne (F : Word → M) (s : Word) :
    delta 1 F s = F (omitAt 0 s) - F (omitAt 1 s) + F (omitAt 2 s) := by
  simp [delta,sum_range_succ,sub_eq_add_neg]

theorem deltaTwo (F : Word → M) (s : Word) :
    delta 2 F s = F (omitAt 0 s) - F (omitAt 1 s) +
        F (omitAt 2 s) - F (omitAt 3 s) := by
  simp [delta,sum_range_succ,sub_eq_add_neg]

end
end KSUnary