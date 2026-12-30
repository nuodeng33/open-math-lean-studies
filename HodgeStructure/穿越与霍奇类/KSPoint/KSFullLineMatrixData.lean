import KSFullStripWestUpper

namespace KSLineMatrix
open CategoryTheory CategoryTheory.Limits KSStrip
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter (Vertex)
open NineTable (Edge src dst)
open KSGrid (Node)
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {X : Node → C}
    (H : ∀ j, East (fun i => X (i,j))) (V : ∀ i, West (fun j => X (i,j)))

abbrev Slot (X : Node → C) := ∀ p q, ShiftedHom (X p) (X q) (1:ℤ)
def retain (H : ∀ j, East (fun i => X (i,j))) (i j k l : Vertex) : ShiftedHom (X (i,j)) (X (k,l)) (1:ℤ) :=
  if t : j=l then by subst l;exact east (H j) i k else 0

def preserve (V : ∀ i, West (fun j => X (i,j))) (i j k l : Vertex) : ShiftedHom (X (i,j)) (X (k,l)) (1:ℤ) :=
  if t : i=k then by subst k;exact west (V i) j l else 0

def row (H : ∀ j, East (fun i => X (i,j))) : Slot X := fun p q => retain H p.1 p.2 q.1 q.2
def column (V : ∀ i, West (fun j => X (i,j))) : Slot X := fun p q => preserve V p.1 p.2 q.1 q.2
def table (H : ∀ j, East (fun i => X (i,j))) (V : ∀ i, West (fun j => X (i,j))) : Slot X := fun p q => row H p q + column V p q

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem rflRow (i j k : Vertex) : row H (i,j) (k,j) = east (H j) i k := by
  rw [row,retain,dite_eq_left rfl]

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem rflCol (i j l : Vertex) : column V (i,j) (i,l) = west (V i) j l := by
  rw [column,preserve,dite_eq_left rfl]

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem dn (i j k l : Vertex) (h : j≠l) : row H (i,j) (k,l)=0 :=
  by rw [row,retain,dite_eq_right h]

omit [∀ (n : ℤ), (shiftFunctor C n).Additive] in
theorem up (i j k l : Vertex) (h : i≠k) : column V (i,j) (k,l)=0 :=
  by rw [column,preserve,dite_eq_right h]

end
end KSLineMatrix