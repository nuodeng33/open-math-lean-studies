import AxisScores
import Mathlib.Data.Fintype.EquivFin

noncomputable section
open Finset
namespace Axis
variable {ι I J P : Type} [Fintype ι]

def detects (J : Type) (T : P → I → Ball ι) :=
  ∀ E : J → Finset (Edge I), (∃ x : I → Ball ι, ∀ j, triggered (E j) x) →
    ∃ p, ∀ j, triggered (E j) (T p)

def signsCover (J : Type) (T : P → I → Bool) :=
  ∀ E : J → Edge I, (∃ y : I → Bool, ∀ j, bitHit y (E j)) →
    ∃ p, ∀ j, bitHit (T p) (E j)

def toSigns (T : P → I → Ball ι) (p : P) : I → Bool := sign ∘ T p
def toVectors (v : Ball ι) (T : P → I → Bool) (p : P) : I → Ball ι := along v ∘ T p

theorem fromTest {v : Ball ι} (hv : Active v)
    {T : P → I → Ball ι} (h : detects J T) : signsCover J (toSigns T) := by
  intro E hy
  obtain ⟨y,hy⟩ := hy
  obtain ⟨p,hp⟩ := h (fun j => {E j})
    ⟨along v ∘ y,fun j => ⟨E j,mem_singleton_self _,(ray hv _ _).mpr (hy j)⟩⟩
  refine ⟨p,fun j => ?_⟩
  have t := hp j
  simp only [triggered,mem_singleton,exists_eq_left] at t
  exact round t

theorem toTest {v : Ball ι} (hv : Active v)
    {T : P → I → Bool} (h : signsCover J T) : detects J (toVectors v T) := by
  intro E hx
  obtain ⟨x,hx⟩ := hx
  have h' (j : J) : ∃ e ∈ E j, bitHit (sign ∘ x) e := rowRound (E j) (hx j)
  choose f hf hg using h'
  obtain ⟨p,hp⟩ := h f ⟨_,hg⟩
  exact ⟨p,fun j => ⟨_,hf j,(ray hv _ _).mpr (hp j)⟩⟩

theorem probes {v : Ball ι} (hv : Active v) :
    (∃ T : P → I → Ball ι, detects J T) ↔ ∃ T : P → I → Bool, signsCover J T :=
  ⟨fun ⟨_,h⟩ => ⟨_,fromTest hv h⟩,fun ⟨_,h⟩ => ⟨_,toTest hv h⟩⟩

theorem reads [Fintype J] {T : P → I → Ball ι} (h : detects J T)
    {E : J → Finset (Edge I)} {R : J → (I → Ball ι) → ℝ}
    (hp : ∀ j x, 0 < R j x) :
    (∃ x, score E R x = 0) ↔ ∃ p, score E R (T p) = 0 := by
  refine ⟨?_,fun ⟨p,he⟩ => ⟨_,he⟩⟩
  rintro ⟨x,hx⟩
  obtain ⟨p,he⟩ := h E ⟨x,(scoreZero E R hp x).mp hx⟩
  exact ⟨p,(scoreZero E R hp _).mpr he⟩

end Axis
