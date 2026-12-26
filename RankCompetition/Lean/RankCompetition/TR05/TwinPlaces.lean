module

public import RankCompetition.TR05.TwinFrame

/-!
The active equations are read on the entire inner square and
on the primary coordinates of every exterior row and column.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

namespace Frame
variable (s : Frame A B I) [Fintype I] (v : I → Node A B) (u : I → Bool → Coeff)

def Free (x : A) (y : B) := (∀ i, x ≠ s.a.p i) ∧ (∀ i, y ≠ s.b.p i) ∧
    (s.a.out x ∨ s.b.out y)

def Silent := ∀ x y, ¬s.Free x y → ∀ h, s.total v u x y h = 0

omit [Fintype I] in
theorem occupied {i j : I} {x : A} {y : B}
    (hx : x = s.a.p i ∨ x = s.a.q i) (hy : y = s.b.p j ∨ y = s.b.q j) :
    ¬s.Free x y := by
  rintro ⟨_,_,h|h⟩
  · exact hx.elim (h i).1 (h i).2
  exact hy.elim (h j).1 (h j).2

omit [Fintype I] in
theorem blank (x : A) (y : B) (h : Bool) (l : I)
    (hx : x ≠ s.a.p l ∧ x ≠ s.a.q l) (hy : y ≠ s.b.p l ∧ y ≠ s.b.q l) :
    entry (s.node l) (v l) (rise (s.w l) h) (u l h) x y = 0 := by
  simp [entry,first,second,radial,base,edge,node,Side.single,spike,hx.1,hx.2,hy.1,hy.2]

theorem single (x : A) (y : B) (h : Bool) (i : I)
    (hx : ∀ l, i ≠ l → x ≠ s.a.p l ∧ x ≠ s.a.q l)
    (hy : ∀ l, i ≠ l → y ≠ s.b.p l ∧ y ≠ s.b.q l) :
    s.total v u x y h = entry (s.node i) (v i) (rise (s.w i) h) (u i h) x y := by
  unfold total
  exact sum_eq_single_of_mem i (mem_univ _) fun l _ hl =>
    s.blank v u x y h l (hx l hl.symm) (hy l hl.symm)

theorem paired (x : A) (y : B) (h : Bool) {i j : I} (hij : i ≠ j)
    (hx : x = s.a.p i ∨ x = s.a.q i) (hy : y = s.b.p j ∨ y = s.b.q j) :
    s.total v u x y h =
      entry (s.node i) (v i) (rise (s.w i) h) (u i h) x y +
      entry (s.node j) (v j) (rise (s.w j) h) (u j h) x y := by
  unfold total
  rw [← sum_subset (subset_univ ({i,j} : Finset I)) (by
    intro l _ hl
    simp only [mem_insert,mem_singleton,not_or] at hl
    apply s.blank v u
    · rcases hx with rfl|rfl <;> simp [Ne.symm hl.1]
    rcases hy with rfl|rfl <;> simp [Ne.symm hl.2])]
  rw [sum_pair hij]

end Frame

end RankCompetition.TR05.Twin
