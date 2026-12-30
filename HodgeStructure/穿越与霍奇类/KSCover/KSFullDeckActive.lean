import KSFullDeckFrame

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B]

def System.conjugate (T : System A) (e : B ≃ₗ[ℂ] A) : System B where
  U a z := e.trans ((T.U a z).trans e.symm)
  varies a m := post (T.varies a (e m)) e.symm.toLinearMap
  unit := by intro z m;simp only [LinearEquiv.trans_apply,T.unit,LinearEquiv.symm_apply_apply]
  comp := by intro a b z m;simp only [LinearEquiv.trans_apply,T.comp,LinearEquiv.apply_symm_apply]

open KSSeed KSLocal KSCov

def frame (L : LatticeMap) (t : Slot) : Frame (Fin 2) where
  D a z := gauge L a z t
  analytic := by
    intro a
    apply observed
    simp only [forwardEntry,LatticeMap.pull]
    exact (stepAnalytic _).comp (L.matrix.contDiff.comp (entire t))
  unit := by intro z;rw [forwardEntry,map_zero,L.pullZero]
  add := by
    intro a b z
    rw [forwardEntry,forwardEntry,forwardEntry,translate,add_comm a b,map_add,L.pullPlus]

theorem reflection (L : LatticeMap) (t : Slot) : reg (fun z => (reversing L z).θ t) :=
  observed _ (L.reverseAnalytic.comp (entire t).neg)

abbrev PairFibre := PairBox (Fin 2) ℂ
abbrev FourFibre := FourBox (Fin 2) ℂ

variable (L : LatticeMap) (v : KSLocal.Chart Slot)

def two (s t : Slot) := (frame L s).pair (frame L t)

def four (s t i j : Slot) : System FourFibre :=
  (Frame.pair ((frame L s).cross (frame L t)) ((frame L i).cross (frame L j))).conjugate
    Change.flatten

def incoming (i : Bool) : System PairFibre :=
  if i then two L v.w v.b else two L v.x v.a

def outgoing (i : Bool) : System PairFibre :=
  if i then two L v.w v.a else two L v.x v.b

def ambient (i : Bool) : System FourFibre :=
  if i then four L v.c v.d v.y v.z else four L v.x v.w v.a v.b

def between (i j : Bool) : System (Module.End ℂ PairFibre) :=
  (incoming L v i).hom (outgoing L v j)

def pairing (i : Bool) : System (FourFibre →ₗ[ℂ] ℂ) :=
  (ambient L v i).hom System.constant

theorem active (a : Γ) (z : V) (p : Bool) :
    (ambient L v p).U a z = KSCov.full (gauge L a z) v p := by cases p <;> rfl

theorem mixed (a : Γ) (z : V) (i j : Bool) :
    (between L v i j).U a z = KSCov.middle (gauge L a z) v i j := by
  cases i <;> cases j <;> rfl

theorem final (a : Γ) (z : V) (p : Bool) :
    (pairing L v p).U a z = KSCov.target (gauge L a z) v p := by cases p <;> rfl

end
end KSDeck