import KSFullCovOutput
import KSFullOuterFinal

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A B : Type*}

def tuple (z : Four → A) : KSLocal.Chart A := ⟨z 0,z 1,z 2,z 3⟩
def vector (u : KSLocal.Chart A) : Four → A := ![u.x,u.w,u.a,u.b]

theorem tupleVec (u : KSLocal.Chart A) : tuple (vector u) = u := by cases u;rfl

theorem vecTuple (z : Four → A) : vector (tuple z) = z := by funext k;fin_cases k <;> rfl

variable [AddCommGroup A] [AddCommGroup B]

def split (k : Fin 6) (z : Four → A) :=
  vector (KSLocal.Chart.split k (tuple z))

def glue (k : Fin 6) (z : Four → A) :=
  vector (KSLocal.Chart.unsplit k (tuple z))

theorem splitGlue (k : Fin 6) (z : Four → A) : split k (glue k z) = z := by
  rw [split,glue,tupleVec,KSLocal.Chart.forwards,vecTuple]

theorem glueSplit (k : Fin 6) (z : Four → A) : glue k (split k z) = z := by
  rw [glue,split,tupleVec,KSLocal.Chart.backwards,vecTuple]

theorem natural (k : Fin 6) (f : A →+ B) (z : Four → A) :
    split k (f ∘ z) = f ∘ split k z := by
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [split,tuple,vector,KSLocal.Chart.split,KSLocal.Chart.crossing,
      KSLocal.Chart.h,KSLocal.Chart.other]

theorem additive (k : Fin 6) (z w : Four → A) :
    split k (z+w) = split k z + split k w := by
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [split,tuple,vector,KSLocal.Chart.split,KSLocal.Chart.crossing,
      KSLocal.Chart.h,KSLocal.Chart.other] <;> abel

theorem first (k : Fin 6) (z : Four → A) :
    split k z 0 = (tuple z).h (KSLocal.Chart.crossing k).1 := rfl

theorem second (k : Fin 6) (z : Four → A) :
    split k z 1 = (tuple z).h (KSLocal.Chart.crossing k).2 := rfl

theorem onCrossing (k : Fin 6) (z : Four → A) :
    (tuple z).meets k ↔ split k z 0 = 0 ∧ split k z 1 = 0 := Iff.rfl

abbrev W := Ambient Four
abbrev D := Atlas.Base Four
abbrev V := KSGerm.V

/-- The first equation belongs to f, the second to g. The Koszul ordering
is g before f, hence the deliberate exchange of the first two pairs. -/
def arrange (z : V) : W :=
  ![(z 2,z 3),(z 0,z 1),(z 4,z 5),(z 6,z 7)]

def unpack (z : W) : V :=
  ![(z 1).1,(z 1).2,(z 0).1,(z 0).2,(z 2).1,(z 2).2,(z 3).1,(z 3).2]

theorem unpackPackage (z : V) : unpack (arrange z) = z := by
  funext i
  fin_cases i <;> rfl

theorem packageUnpack (z : W) : arrange (unpack z) = z := by
  funext i
  fin_cases i <;> rfl

theorem packageZero : arrange 0 = 0 := by funext i;fin_cases i <;> rfl

theorem glueZero (k : Fin 6) : glue k (0:W) = 0 := by
  have a := additive k (0:W) 0
  rw [zero_add,left_eq_add] at a
  exact (congrArg (glue k) a).symm.trans (glueSplit _ _)

end
end KSPatch