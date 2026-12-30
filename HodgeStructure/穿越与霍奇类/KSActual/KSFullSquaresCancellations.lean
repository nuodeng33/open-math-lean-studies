import KSFullSquaresBands

namespace KSSquares
open CategoryTheory CategoryTheory.Preadditive
open scoped Matrix Manifold ContDiff
noncomputable section

open KSCarrier (Objects Arrows)
open KSConvey (Ambient)
open KSSegment (Split concentrated part)
open KSUntie (family)
open KSPresent (fullLeft fullRight)
open KSTag (Position)
open scoped KSSite
variable {A B C B' : Ambient} {U : Objects Ambient}

variable (a : Band A) (b : Band B) (b' : Band B') (c : Band C)

def cancels (f : ShiftedHom A B 1) (g : ShiftedHom B C 1)
    (f' : ShiftedHom A B' 1) (g' : ShiftedHom B' C 1) :=
  ∀ i : a.idx, ∀ k : c.idx,
    (∑ j : b.idx, ShiftedHom.comp (part a.pieces b.pieces f i j)
      (part b.pieces c.pieces g j k) (show (1:ℤ)+1=2 by decide)) +
    (∑ j : b'.idx, ShiftedHom.comp (part a.pieces b'.pieces f' i j)
      (part b'.pieces c.pieces g' j k) (show (1:ℤ)+1=2 by decide))=0

theorem descent (f : ShiftedHom A B 1) (g : ShiftedHom B C 1)
    (f' : ShiftedHom A B' 1) (g' : ShiftedHom B' C 1)
    (h : ShiftedHom.comp f g (show (1:ℤ)+1=2 by decide) +
      ShiftedHom.comp f' g' (show (1:ℤ)+1=2 by decide)=0) :
    cancels a b b' c f g f' g' := by
  intro i l
  rw [KSSegment.aggregate,KSSegment.aggregate,part,part,←comp_add,←add_comp,h,
    CategoryTheory.Limits.zero_comp,CategoryTheory.Limits.comp_zero]

end
end KSSquares