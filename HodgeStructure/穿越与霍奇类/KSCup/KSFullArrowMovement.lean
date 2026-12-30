import KSFullArrowSingle

namespace KSArrow
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Γ V Slot PairFibre FourFibre slots reversing compare reversal gauge step)
variable (L : LatticeMap)
variable (k : Fin 6) (p i : Bool)

def before := (KSDeck.incoming L (slots k) i).hom (KSDeck.ambient L (slots k) p)
def after := (KSDeck.ambient L (slots k) p).hom (KSDeck.outgoing L (slots k) i)
def terminal := (KSDeck.outgoing L (slots 5) i).hom KSDeck.System.constant

def enter (z : V) := (reversing L z).enter (slots k) p i
def leave (z : V) := (reversing L z).leave (slots k) p i
def start (z : V) := (reversing L z).start (slots 4) i 1
def finish (_z : V) := (KSKoszul.evaluation : PairFibre →ₗ[ℂ] ℂ)

theorem entrance (b : Bool) (t : slotAt k b=KSCov.first i)
    (a : Γ) (z : V) (h : KSReframe.normal b z) :
    (before L k p i).U a z (enter L k p i z) = enter L k p i (KSDeck.shift a z) := by
  apply LinearMap.ext
  intro X
  let Y := ((KSDeck.incoming L (slots k) i).U a z).symm X
  have u := leg k a z b h
  rw [t] at u
  have d : KSCov.full (gauge L a z) (slots k) p ((reversing L z).enter (slots k) p i Y) =
      (KSCov.replace (reversing L z) (gauge L a z)).enter (slots k) p i
        (KSCov.entry (gauge L a z) (slots k) i Y) := by
    have r := KSCov.enters (reversal L) (KSDeck.step L) (compare (slots k) a z) p i u Y
    cases p <;> cases i <;> exact r
  have c : KSCov.entry (gauge L a z) (slots k) i Y = X := by
    have w := ((KSDeck.incoming L (slots k) i).U a z).apply_symm_apply X
    cases i <;> exact w
  rw [c,KSDeck.replaced,←KSDeck.active] at d
  exact d

theorem departure (b : Bool) (t : slotAt k b=KSCov.lastAt i)
    (a : Γ) (z : V) (h : KSReframe.normal b z) :
    (after L k p i).U a z (leave L k p i z) = leave L k p i (KSDeck.shift a z) := by
  apply LinearMap.ext
  intro X
  let Y := ((KSDeck.ambient L (slots k) p).U a z).symm X
  have u := leg k a z b h
  rw [t] at u
  have d : KSCov.exit (gauge L a z) (slots k) i ((reversing L z).leave (slots k) p i Y) =
      (KSCov.replace (reversing L z) (gauge L a z)).leave (slots k) p i
        (KSCov.full (gauge L a z) (slots k) p Y) := by
    have r := KSCov.leaves (reversal L) (KSDeck.step L) (compare (slots k) a z) p i u Y
    cases p <;> cases i <;> exact r
  have c : KSCov.full (gauge L a z) (slots k) p Y = X := by
    rw [←KSDeck.active]
    exact LinearEquiv.apply_symm_apply _ _
  rw [c,KSDeck.replaced] at d
  cases i <;> exact d

theorem beginning (a : Γ) (z : V) (h : KSReframe.normal (!i) z) :
    (KSDeck.incoming L (slots 4) i).U a z (start L i z) =
      start L i (KSDeck.shift a z) := by
  have r := startVertex (reversal L) (KSDeck.step L) (compare (slots 4) a z)
    i (leg _ _ _ _ h)
  rw [start,start,←KSDeck.replaced]
  cases i <;> exact r

theorem completion (a : Γ) (z : V) (h : KSReframe.normal (!i) z) :
    (terminal L i).U a z (finish z) = finish (KSDeck.shift a z) := by
  apply LinearMap.ext
  intro X
  let A := (KSDeck.outgoing L (slots 5) i).U a z
  have u : KSKoszul.evaluation (A (A.symm X)) = KSKoszul.evaluation (A.symm X) := by
    have c := finalVertex (KSDeck.step L) (compare (slots 5) a z) i
       (leg _ _ _ _ h) (A.symm X)
    cases i <;> exact c
  rw [LinearEquiv.apply_symm_apply] at u
  exact u.symm

end
end KSArrow