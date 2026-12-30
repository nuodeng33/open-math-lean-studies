import KSFullAssemblyMatrix

namespace KSAssembly
open KSBlock KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ slots)
open KSPlane (reset Lift admissible ambient incoming outgoing)
open KSPaths (pathA pathB pathC oppositeA oppositeB oppositeC)
open KSPush (a b c d dual convert)
open KSLocal (Reflection)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L) (z : V)

def positive :=
  (∀ p, launch (ambient L (admissible 4) p) (pathA X p false) (pathA X p true) 4) ∧
  (∀ i j, let k := Reflection.which i j
    mixed false (KSPlane.between L (admissible k) i j)
      (pathB X i j false) (pathB X i j true) k) ∧
  (∀ p, finish (KSPlane.pairing L (admissible 5) p) (pathC X p false) (pathC X p true) 5)

def negative :=
  (∀ p, finish (dual (dual (ambient L (admissible 4) p)))
    (oppositeA X p false) (oppositeA X p true) 4) ∧
  (∀ i j, let k := Reflection.which i j
    mixed true ((dual (outgoing L (admissible k) j)).hom (dual (incoming L (admissible k) i)))
      (oppositeB X i j false) (oppositeB X i j true) k) ∧
  (∀ p, launch (dual (ambient L (admissible 5) p))
    (oppositeC X p false) (oppositeC X p true) 5)

theorem positiveAll : positive X := by
  obtain ⟨u,v,w⟩ := KSReadout.forward X
  exact ⟨fun p => launchAt _ _ _ 4 (u p),
    fun i j => mixedAt false _ _ _ (Reflection.which i j) (v i j),
    fun p => finishAt _ _ _ 5 (w p)⟩

theorem negativeAll : negative X := by
  obtain ⟨u,v,w⟩ := KSReadout.backward X
  exact ⟨fun p => finishAt _ _ _ 4 (u p),
    fun i j => mixedAt true _ _ _ (Reflection.which i j) (v i j),
    fun p => launchAt _ _ _ 5 (w p)⟩

def verified (B : KSReceipt.Tables) :=
  KSFactors.verified B ∧ (∀ z, forward (B false) z ∧ reverse (B true) z) ∧
  positive (B false) ∧ negative (B true)

theorem all : (∃ B : KSReceipt.Tables, verified B) ∧ ∀ B : KSReceipt.Tables, verified B := by
  obtain ⟨⟨B,h⟩,r,_⟩ := KSFactors.all
  exact ⟨⟨B,h,fun z => ⟨direct _ z,opposite _ z⟩,positiveAll _,negativeAll _⟩,
    fun T => ⟨r T,fun z => ⟨direct _ z,opposite _ z⟩,positiveAll _,negativeAll _⟩⟩

end
end KSAssembly