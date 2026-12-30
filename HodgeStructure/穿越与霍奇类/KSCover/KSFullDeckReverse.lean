import KSFullDeckSlot

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal KSCov

variable (L : LatticeMap)

def step (u : Key) : Change (Fin 2) ℂ where
  A := L.pull u.2 u.1
  B := L.pull (-u.2) (u.1+displacement u.2)
  left := by rw [←L.pullPlus,neg_add_cancel,L.pullZero]
  right := by
    have t : u.1+displacement u.2+displacement (-u.2) = u.1 := by
      change u.1+holonomy u.2+holonomy (-u.2) = u.1
      rw [map_neg,add_neg_cancel_right]
    have p := L.pullPlus u.2 (-u.2) (u.1+displacement u.2)
    rw [add_neg_cancel,L.pullZero,t] at p
    exact p.symm

def reversal : Reflection Key (Fin 2) ℂ where
  θ u := L.inversion (-u.1)
  coherence := by
    intro u
    change L.inversion (-u.1) * L.inversion (- -u.1) = 1
    rw [neg_neg,L.reverseTwice]

def reversing (z : V) : Reflection Slot (Fin 2) ℂ where
  θ t := L.inversion (-input t z)
  coherence := fun t => (reversal L).coherence (read 0 z t)

def gauge (a : Γ) (z : V) (t : Slot) := step L (read a z t)

theorem forwardEntry (a : Γ) (z : V) (t : Slot) :
    (gauge L a z t).A = L.pull (charge t a) (input t z) := rfl

theorem backwardEntry (a : Γ) (z : V) (t : Slot) :
    (gauge L a z t).B = L.pull (-(charge t a)) (input t (shift a z)) := by
  rw [translate];rfl

theorem transformed (a : Γ) (z : V) (t : Slot) :
    (gauge L a z t).A * (reversing L z).θ t =
      (reversing L (shift a z)).θ t * (gauge L a z (-t)).A := by
  change L.pull (charge t a) (input t z) * L.inversion (-input t z) =
    L.inversion (-input t (shift a z)) * L.pull (-charge t a) (-input t z)
  have e := L.reversePull (-charge t a) (-input t z)
  have k : displacement (-charge t a) = -displacement (charge t a) := map_neg holonomy _
  rw [neg_neg,neg_neg,k,←neg_add,←translate] at e
  exact e.symm

theorem replaced (a : Γ) (z : V) :
    KSCov.replace (reversing L z) (gauge L a z) = reversing L (shift a z) := by
  have p : (KSCov.replace (reversing L z) (gauge L a z)).θ =
      (reversing L (shift a z)).θ := by
    funext t
    rw [←KSCov.reverse,Change.value,transformed,mul_assoc,Change.right,mul_one]
  exact (Reflection.mk.injEq _ _ _ _).mpr p

end
end KSDeck