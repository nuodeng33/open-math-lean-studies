import TwinRowsReal

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

variable {P I J H : Type*} [AddCommGroup H] [Module ℝ H]
  (f : P → H →ₗ[ℝ] ℝ) (a : P → ℝ)

variable [Fintype P] [Fintype J] (blk : P → J) (z : I → P)
    (ha : valid f a) (h : flat f a)
    (hc : cancels blk f) (hi : LinearIndependent ℝ (f ∘ z))
include ha h hc hi

variable [Fintype I]

theorem both :
    (∃ y : Bool → I → P, success blk f (f ∘ z) y ℝ ∧
        (∀ i, ∃ b, y b i = z i) ∧
        (∀ b i, ∃ t : ℝ, t ≠ 0 ∧ f (y b i) = t • f (z i))) ∧
    Fintype.card I ≤ ∑ j, (fibre blk j).card / 2 := by
  obtain ⟨s,hz⟩ := copy_rows f a blk z ha h hc hi
  obtain ⟨a',ha'⟩ := two_lists blk f (f ∘ z) s hi hc
  have hh : success blk f (f ∘ z) (chosen f (f ∘ z) s a') ℝ :=
    ⟨separate _ _ s hi a',ha',independent _ _ s hi a',spaces _ _ s a'⟩
  refine ⟨⟨_,hh,?_,?_⟩,sum_bound _ _ _ hh⟩
  · intro i
    obtain ⟨_,b,_,_,he⟩ := paired_row f (f ∘ z) s i a'
    exact ⟨b,he.trans (hz i)⟩
  · exact fun b i => ⟨_,s.nz (i,flip a' b i),value _ _ s a' b i⟩

end TwinRows
