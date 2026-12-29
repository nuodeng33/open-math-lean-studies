module

public import LogRank.ErasureCube

/-! Column selection from finitely many families. The selector can be chosen after the column and the erasures are known. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable {E : Matrix X Y ℝ}

def mask (E : Matrix X Y ℝ) (a : Y → I) (i : I) : Matrix X Y ℝ :=
  Matrix.of fun x y => if a y = i then E x y else 1

def Menu (f : X → Y → Bool) (E : Matrix X Y ℝ) (d z : ℕ) :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ 2^z ∧
    ∃ a : Y → I, ∀ i, Small f (mask E a i) d

theorem Small.menu (h : Small f E d) : Menu f E d 0 := by
  refine ⟨Unit,inferInstance,by simp,fun _ => (),fun i => ?_⟩
  have he : mask E (fun _ => ()) () = E := by ext;simp [mask]
  cases i
  rw [he]
  exact @h

variable [Fintype Y]

theorem Menu.few (h : Menu f E d z) (s : ℕ) : Few f E s (z+height s*d) := by
  obtain ⟨I,_,hc,a,hv⟩ := h
  intro m hm l
  let F := fun i => patterns f (mask E a i) l
  have hs : patterns f E l ⊆ univ.biUnion F := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_patterns.mp hp
    apply mem_biUnion.mpr
    refine ⟨a y,mem_univ _,mem_patterns.mpr ⟨y,?_,rfl⟩⟩
    intro i
    simpa [mask] using hy i
  have hl := card_biUnion_le_card_mul univ F (2^(height s*d)) (fun i _ => Small.few (d := d) (hv i) s hm l)
  rw [card_univ] at hl
  rw [pow_add]
  exact (card_le_card hs).trans (hl.trans (Nat.mul_le_mul_right _ hc))

theorem Few.mono {r' z' : ℕ} (h : Few f E r z)
    (hr : r' ≤ r) (hz : z ≤ z') : Few f E r' z' :=
  fun hm l => (h (hm.trans hr) l).trans (Nat.pow_le_pow_right (by decide) hz)

end LogRank.Erasure
