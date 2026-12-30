import KSFullWorldSame

namespace KSOutcome
open CategoryTheory KSSite KSWorld KSDetection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ planeMap surface)
open KSSeed (Period)
open KSBlock (singleBar stage defaultD)
open KSChannel (beginAt endAt input mid output)
open KSRidge (B C P R Diagram left right last r)
open KSLevel (Weight)
open KSRegular (Model simple each)
open KSNetwork (Nodes regular compatible products)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable {s t : Fin 6} {L : Diagram X Y Z} {N : Nodes X Y Z}

open KSDetection (root west center east endStage)
variable (h : regular s t N) (u : KSSheaf.diagram s t L) (v : compatible s t N L)

def α (i : Bool) :=
  edge s (root h) (west h i) (KSSheaf.a u i) (v.1 i) (u.1.1.1 i)
def β (p i : Bool) :=
  edge s (west h i) (center h p) (KSSheaf.b u p i) (v.2.1 p i) (u.1.1.2.1 p i)
def γ (p j : Bool) :=
  edge s (center h p) (east h j) (KSSheaf.c u p j) (v.2.2.1 p j) (u.1.1.2.2.1 p j)
def δ (j : Bool) :=
  edge s (east h j) (endStage h) (KSSheaf.d u j) (v.2.2.2 j) (u.1.1.2.2.2 j)

def opening (p i : Bool) :=
  ShiftedHom.comp (α h u v i) (β h u v p i) (show (1:ℤ)+1=2 by decide)
def crossing (i j p : Bool) :=
  ShiftedHom.comp (β h u v p i) (γ h u v p j) (show (1:ℤ)+1=2 by decide)
def closing (p j : Bool) :=
  ShiftedHom.comp (γ h u v p j) (δ h u v j) (show (1:ℤ)+1=2 by decide)

end
end KSOutcome