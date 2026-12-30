import KSFinalIlLayer
import Mathlib.Tactic.Abel

namespace KSFinal
namespace IntegralLimit

open Finset

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
variable {P : ℕ → AddSubgroup M} {S : Finset ι} {a b u : ι} {k : ℕ}
    {f g : Finset ι → M}

/-- With other inputs fixed this is the four-slot wedge expansion. -/
theorem paired_difference {V : Type*} [AddCommGroup V] (F : V →+ V →+ M)
    (x y z w : V) :
    F x y - F z w = (F (x + z) (y - w) + F x w) - F z y := by
  rw [map_add, AddMonoidHom.add_apply, map_sub, map_sub]
  abel

/-- Fixed single slots label a frame. Two free slots can be replaced by
three signed pairs of new single slots. The hypotheses are local to each
four-dimensional coordinate change. -/
structure Frames (ι M A : Type*) [DecidableEq ι] [AddCommGroup M] where
  read : A → Finset ι → M
  valid : A → Finset ι → ℕ → Prop
  four : ∀ {e S k}, valid e S (k+1) → ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    ∃ i j l, valid i ((S.erase a).erase b) k ∧
             valid j ((S.erase a).erase b) k ∧
             valid l ((S.erase a).erase b) k ∧
             ∀ J ⊆ (S.erase a).erase b, J.card = k →
                (read i J + read j J) - read l J =
                  read e (insert a J) - read e (insert b J)

variable {A : Type*}

def Obeys (F : Frames ι M A) (Q : ℕ → AddSubgroup M) : Prop :=
  ∀ {e T j}, F.valid e T j → ∀ J ⊆ T, J.card = j → F.read e J ∈ Q j

lemma Tests.add (hf : Tests P S k f) (hg : Tests P S k g) (h : Antitone P) :
    Tests P S k (fun J ↦ f J + g J) := by
  obtain ⟨x,hx,he⟩ := hf.rebuild h
  obtain ⟨y,hy,hf'⟩ := hg.rebuild h
  refine (slice_iff h).mpr ⟨_,hx.add hy,?_⟩
  exact fun J hj hc ↦ congrArg₂ (· + ·) (he J hj hc) (hf' J hj hc)

end IntegralLimit
end KSFinal
