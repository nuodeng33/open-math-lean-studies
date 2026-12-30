import KSFullScanSplitRetract
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace KSAnchor
open CategoryTheory HomologicalComplex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSJet (Cat Object)
open KSPin (R evaluate)
variable {p : V} {K L : Object p} {i : ℤ}

/-- A closed vector, paired to one by a residue-field functional
which kills boundaries. This is stronger than nonexactness alone. -/
structure Mark (K : Object p) (i : ℤ) where
  y : K.X i
  a : K.X i →ₛₗ[evaluate p] ℂ
  split : a y = 1
  closed : ∀ j, i+1=j → K.d i j y=0
  kills : ∀ j, j+1=i → ∀ z, a (K.d j i z)=0

def along (e : K ≅ L) (r : Mark K i) : Mark L i where
  y := e.hom.f i r.y
  a := r.a.comp (e.inv.f i).hom
  split := by
    have h := congrArg (fun u : K ⟶ K => u.f i) e.hom_inv_id
    change r.a (((e.hom ≫ e.inv).f i) r.y)=1
    rw [h]
    exact r.split
  closed := by
    intro j t
    rw [←ModuleCat.comp_apply,e.hom.comm,ModuleCat.comp_apply,r.closed j t]
    exact map_zero (e.hom.f j).hom
  kills := by
    intro j t z
    change r.a (e.inv.f i (L.d j i z))=0
    rw [←ModuleCat.comp_apply,←e.inv.comm,ModuleCat.comp_apply]
    exact r.kills j t _

def reindex (m n : ℤ) (r : Mark K (n+m)) : Mark (K⟦m⟧) n where
  y := r.y
  a := r.a
  split := r.split
  closed := by
    intro j t
    have h := r.closed (j+m) (by omega)
    change (m.negOnePow • K.d (n+m) (j+m)) r.y=0
    rcases Int.units_eq_one_or m.negOnePow with w|w
    · rw [w,one_smul,h]
    rw [w,Units.neg_smul,one_smul]
    change -(K.d (n+m) (j+m) r.y)=0
    rw [h,neg_zero]
  kills := by
    intro j t z
    have h := r.kills (j+m) (by omega) z
    change r.a ((m.negOnePow • K.d (j+m) (n+m)) z)=0
    rcases Int.units_eq_one_or m.negOnePow with w|w
    · rw [w,one_smul,h]
    rw [w,Units.neg_smul,one_smul]
    change r.a (-(K.d (j+m) (n+m) z))=0
    rw [map_neg,h,neg_zero]

end
end KSAnchor