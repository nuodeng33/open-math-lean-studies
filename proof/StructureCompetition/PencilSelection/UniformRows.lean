module

public import StructureCompetition.PencilSelection.CheckedMinor

/-!
# Uniform enclosures for the triangular quotient

PAIR-OBSTRUCTION.md §3. Each envelope depends on the integer rows,
not on a chosen real coefficient vector inside the box. Prove this
once by induction on the triangular recursion.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def SameBox (u v : CheckedScalar) := u.box=v.box

variable {u v a b : CheckedScalar}

theorem SameBox.add (h : SameBox u v) (k : SameBox a b) : SameBox (u+a) (v+b) :=
  congrArg₂ Enclosure.plus h k

theorem SameBox.sub (h : SameBox u v) (k : SameBox a b) : SameBox (u-a) (v-b) :=
  congrArg₂ Enclosure.plus h (congrArg Enclosure.negate k)

theorem SameBox.mul (h : SameBox u v) (k : SameBox a b) : SameBox (u*a) (v*b) :=
  congrArg₂ Enclosure.times h k

theorem sameBox_sum {f g : ℕ → CheckedScalar} (h : ∀ i, SameBox (f i) (g i)) (n : ℕ) :
    SameBox (checkedSum f n) (checkedSum g n) := by
  induction n with
  | zero => exact Eq.refl _
  | succ n ih => exact ih.add (h n)

theorem sameBox_series (z : InBox) (q n : ℕ) :
    SameBox (checkedSeries z q n) (checkedSeries midSeed q n) := by
  induction q generalizing n with
  | zero => exact Eq.refl _
  | succ q ih =>
    rw [checkedSeries,checkedSeries]
    apply SameBox.sub (Eq.refl _)
    apply sameBox_sum
    intro i
    apply SameBox.mul (ih i)
    exact Eq.refl _

def commonLaurent (z : InBox) (n : ℕ) : CheckedScalar :=
  ⟨(checkedLaurent z n).val,(checkedLaurent midSeed n).box,by
    rw [show (checkedLaurent midSeed n).box = (checkedLaurent z n).box
      from Eq.symm (sameBox_series z n n)]
    exact (checkedLaurent z n).proof⟩

def commonMinor (z : InBox) :=
  let r := commonLaurent z
  let a := checkedAlpha r
  let b := checkedBeta r
  let w := (checkedOdd z).divide a b
  checkedPaired r (checkedSecond z 18-checkedFirst z 22/2)
    (checkedSecond z 17-checkedFirst z 21/2) w.residue (w.slope a b)

theorem commonLaurent_val (z : InBox) (n : ℕ) :
    (commonLaurent z n).val = ratioAt (seedF z.val) (seedG z.val) n :=
  checkedLaurent_val z n

theorem commonMinor_val (z : InBox) :
    (commonMinor z).val = mixedMinor (seedF z.val) (seedG z.val) :=
  by
    have he : ratioAt (seedF z.val) (seedG z.val) = fun n => (commonLaurent z n).val :=
      funext (fun n => (commonLaurent_val z n).symm)
    rw [mixedMinor,he]
    rfl

end
end StructureCompetition.PencilSelection
