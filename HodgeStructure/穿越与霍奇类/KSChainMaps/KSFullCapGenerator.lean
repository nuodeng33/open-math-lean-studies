import KSFullCapSigns

namespace KSCap
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

variable (p : ℕ) (F : Word → M →+ N)

def read (n : ℕ) (s : Word) : M →+ KSBar.Group N :=
  if p ≤ n then
    coefficient p • (atom (n-p) (advance p s)).comp ((F s).comp (grade A p))
  else 0

def cap : KSBar.Group M →+ KSBar.Group N := extend (read A p F)

theorem during {p : ℕ} {F : Word → M →+ N} (h : order p F) (n : ℕ) :
    order n (read A p F n) := by
  intro s t r
  by_cases g : p ≤ n
  · have d : atom (M:=N) (n-p) (advance p s) = atom (n-p) (advance p t) := by
      apply respects
      exact fun i e => r (p+i) (by omega)
    simp only [read,g,ite_true,d,h s t (fun i u => r i (by omega))]
  simp only [read,ite_eq_right g]

theorem evaluate {p : ℕ} {F : Word → M →+ N} (h : order p F) (n : ℕ)
    (s : Word) (x : M) :
    cap A p F (atom n s x) =
     if p ≤ n then coefficient p • atom (n-p) (advance p s) (F s (grade A p x)) else 0 := by
  rw [cap,applied _ (during A h)]
  unfold read
  split <;> rfl

theorem zero {p : ℕ} {F : Word → M →+ N} (h : order p F) {n : ℕ}
    (k : n < p) (s : Word) (x : M) :
    cap A p F (atom n s x) = 0 := by
  rw [evaluate A h,ite_eq_right (by omega)]

theorem effect {p : ℕ} {F : Word → M →+ N} (h : order p F) (n : ℕ)
    (s : Word) (x : M) :
    cap A p F (atom (p+n) s x) =
      coefficient p • atom n (advance p s) (F s (grade A p x)) := by
  rw [evaluate A h,ite_eq_left (by omega),Nat.add_sub_cancel_left]

end
end KSCap