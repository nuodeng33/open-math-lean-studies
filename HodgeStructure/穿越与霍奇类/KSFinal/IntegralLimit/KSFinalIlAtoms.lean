import KSFinalIlRebuild

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

def atom (T : Finset ι) (c : M) (J : Finset ι) : M := if T ⊆ J then c else 0

/-- Finite signed sums of actual subset indicators. -/
inductive Polynomial (P : ℕ → AddSubgroup M) : (Finset ι → M) → Prop
| mono (T : Finset ι) {c : M} (hc : c ∈ P T.card) : Polynomial P (atom T c)
| sub {f g : Finset ι → M} (hf : Polynomial P f) (hg : Polynomial P g) :
    Polynomial P (fun J ↦ f J - g J)

lemma gate_atom (u : ι) (T : Finset ι) (c : M) :
    gate u (atom T c) = atom (insert u T) c := by
  funext J
  by_cases hu : u ∈ J <;> simp [gate, atom, insert_subset_iff, hu]

lemma Polynomial.select (h : Antitone P) (u : ι) (hf : Polynomial (shift P) f) :
    Polynomial P (gate u f) := by
  induction hf with
  | mono T hc =>
    rw [gate_atom]
    exact .mono _ (h (card_insert_le ..) hc)
  | @sub f g _ _ ih jk =>
    have he : gate u (fun J ↦ f J - g J) = fun J ↦ gate u f J - gate u g J := by
      funext J
      by_cases hu : u ∈ J <;> simp [gate, hu]
    rw [he]
    exact .sub ih jk

lemma Expr.poly (hf : Expr P f) (h : Antitone P) : Polynomial P f := by
  induction hf with
  | @const P c hc =>
    have he : (fun _ : Finset ι ↦ c) = atom ∅ c := by ext; simp [atom]
    rw [he]
    exact .mono _ hc
  | sub _ _ ih jk => exact .sub (ih h) (jk h)
  | mask a _ ih => exact Polynomial.select h a (ih (shift_anti h))

lemma atom_expr {T : Finset ι} {c : M} (hc : c ∈ P T.card) : Expr P (atom T c) := by
  induction T using Finset.induction_on generalizing P with
  | empty =>
    have he : atom (∅ : Finset ι) c = fun _ ↦ c := by ext; simp [atom]
    rw [he]
    exact .const hc
  | @insert a T ha ih =>
    rw [← gate_atom]
    rw [card_insert_of_notMem ha] at hc
    exact .mask _ (ih hc)

lemma Polynomial.expr (hf : Polynomial P f) : Expr P f := by
  induction hf with
  | mono _ hc => exact atom_expr hc
  | sub _ _ ih jk => exact .sub ih jk

/-- Denominator-free reconstruction, valid for all abelian coefficient groups. -/
theorem integer_slice (h : Antitone P) : Tests P S k f ↔
    ∃ g, Polynomial P g ∧ ∀ J ⊆ S, J.card = k → g J = f J := by
  rw [slice_iff h]
  exact ⟨fun ⟨g,hg,he⟩ ↦ ⟨g,hg.poly h,he⟩, fun ⟨g,hg,he⟩ ↦ ⟨g,hg.expr,he⟩⟩

end IntegralLimit
end KSFinal
