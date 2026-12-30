import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Subgroup.Basic

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

def shift (P : ℕ → AddSubgroup M) : ℕ → AddSubgroup M := fun i ↦ P (i+1)

def gate (a : ι) (f : Finset ι → M) (J : Finset ι) : M := if a ∈ J then f J else 0

def oneOut (a b : ι) (J : Finset ι) := insert a ((J.erase a).erase b)

def swapD (a b : ι) (f : Finset ι → M) (J : Finset ι) : M :=
  f (oneOut a b J) - f (oneOut b a J)

/-- Square-free expressions, formed without dividing coefficients. -/
inductive Expr : (ℕ → AddSubgroup M) → (Finset ι → M) → Prop
| const {P : ℕ → AddSubgroup M} {c : M} (hc : c ∈ P 0) : Expr P (fun _ ↦ c)
| sub {P : ℕ → AddSubgroup M} {f g : Finset ι → M}
    (hf : Expr P f) (hg : Expr P g) : Expr P (fun J ↦ f J - g J)
| mask {P : ℕ → AddSubgroup M} {f : Finset ι → M} (a : ι)
    (hf : Expr (shift P) f) : Expr P (gate a f)

theorem Expr.add (hf : Expr P f) (hg : Expr P g) : Expr P (fun J ↦ f J + g J) := by
  simpa [sub_eq_add_neg] using hf.sub ((Expr.const ((P 0).zero_mem)).sub hg)

theorem Expr.relax (hf : Expr P f) {Q : ℕ → AddSubgroup M}
    (hPQ : ∀ i, P i ≤ Q i) : Expr Q f := by
  induction hf generalizing Q with
  | const hc => exact .const (hPQ 0 hc)
  | sub _ _ ih jk => exact .sub (ih hPQ) (jk hPQ)
  | mask a _ ih => exact .mask a (ih (fun i ↦ hPQ (i+1)))

theorem shift_anti (h : Antitone P) : Antitone (shift P) :=
  fun _ _ hij ↦ h (Nat.add_le_add_right hij 1)

theorem Expr.val (hf : Expr P f) (h : Antitone P) (J : Finset ι) : f J ∈ P 0 := by
  induction hf with
  | const hc => exact hc
  | sub _ _ ih jk => exact AddSubgroup.sub_mem _ (ih h) (jk h)
  | mask a _ ih =>
    unfold gate
    split
    · exact h (Nat.zero_le 1) (ih (shift_anti h))
    · exact AddSubgroup.zero_mem _

end IntegralLimit
end KSFinal
