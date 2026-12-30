import KSFullComponentToMeet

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

structure Band (A : Ambient) where
  idx : Type
  inst : Fintype idx
  pieces : @Split A idx inst

scoped instance finite {A : Ambient} (b : Band A) : Fintype b.idx := b.inst

structure Layout (U : Objects Ambient) where
  root : Band U.root
  west : ∀ i, Band (U.west i)
  center : ∀ p, Band (U.center p)
  east : ∀ j, Band (U.east j)
  finish : Band U.finish

def first (s : KSOuter.Vertex) : Band (KSIncidence.left (family false) s) where
  idx := Position false s
  inst := inferInstanceAs (Fintype (Position false s))
  pieces := (KSComponent.left s).parts

def second (s : KSOuter.Vertex) : Band (KSIncidence.right (family true) s) where
  idx := Position true s
  inst := inferInstanceAs (Fintype (Position true s))
  pieces := (KSComponent.right s).parts

def left : Layout (family false) where
  root := first 6
  west
    | false => first 2
    | true => first 5
  center
    | false => first 0
    | true => first 1
  east
    | false => first 3
    | true => first 4
  finish := first 7

def right : Layout (family true) where
  root := second 7
  west
    | false => second 3
    | true => second 4
  center
    | false => second 0
    | true => second 1
  east
    | false => second 2
    | true => second 5
  finish := second 6

end
end KSSquares