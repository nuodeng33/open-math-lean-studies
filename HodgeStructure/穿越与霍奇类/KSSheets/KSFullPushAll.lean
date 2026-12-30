import KSFullPushOpposite

namespace KSPush
open KSUnary KSOperator KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Lift Cell admissible incoming outgoing ambient)
open KSDeck (Γ V slots)
open KSLocal (Reflection)
open KSPaths (opening closing pathA pathB pathC oppositeA oppositeB oppositeC)
open KSDg (full)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)
    (m : Γ) (z : V) {n : ℕ} (w : Cell n)

open KSTurn (transpose)

def left :=
  (∀ p i, sourceMap (R:=ℂ) (read (ambient L (admissible 4) p) m z (pathA X p i) w) =
      full (KSDg.first (R:=ℂ) (!i)) fromOne (a X m z i)
        (b X m z 4 (!(!i)) p i) n (word w)) ∧
  (∀ i j p, let k := Reflection.which i j
    middleMap (read (KSPlane.between L (admissible k) i j) m z (pathB X i j p) w) =
      full fromOne intoOne (b X m z k false p i) (c X m z k true p j) n (word w)) ∧
  (∀ p i, targetMap (read (KSPlane.pairing L (admissible 5) p) m z (pathC X p i) w) =
      full intoOne (KSDg.last i) (c X m z 5 i p i) (d X m z i) n (word w))

theorem leftVerified : left X m z w :=
  ⟨twoA X m z w,twoB X m z w,twoC X m z w⟩

def right :=
  (∀ p i, targetMap (read (dual (dual (ambient L (admissible 4) p))) m z (oppositeA X p i) w) =
      full intoOne (KSDg.last i)
        (convert (transpose (KSDeck.incoming L (KSDeck.slots 4) i) (KSDeck.ambient L (KSDeck.slots 4) p))
          (b X m z 4 (!(!i)) p i))
        (convert (KSTurn.evaluation (KSDeck.incoming L (KSDeck.slots 4) i)) (a X m z i)) n (word w)) ∧
  (∀ i j p, let k := Reflection.which i j
    let T := incoming L (admissible k) i
    let Q := outgoing L (admissible k) j
    middleMap (invert (read ((dual Q).hom (dual T)) m z (oppositeB X i j p) w)) =
      full fromOne intoOne
        (convert (transpose (KSDeck.ambient L (KSDeck.slots k) p) (KSDeck.outgoing L (KSDeck.slots k) j))
          (c X m z k true p j))
        (convert (transpose (KSDeck.incoming L (KSDeck.slots k) i) (KSDeck.ambient L (KSDeck.slots k) p))
          (b X m z k false p i)) n (word w)) ∧
  (∀ p i, sourceMap (R:=ℂ) (read (dual (ambient L (admissible 5) p)) m z (oppositeC X p i) w) =
      full (KSDg.first (R:=ℂ) (!i)) fromOne (d X m z i)
        (convert (transpose (KSDeck.ambient L (KSDeck.slots 5) p) (KSDeck.outgoing L (KSDeck.slots 5) i))
          (c X m z 5 i p i)) n (word w))

theorem rightVerified : right X m z w :=
  ⟨backA X m z w,backB X m z w,backC X m z w⟩

def actual :=
  KSPaths.attached X ∧ KSPaths.atPoint X ∧ KSPaths.direct X ∧ KSPaths.reverse X ∧
  (∀ p i, ∃! t, KSPaths.startsAt X p i t) ∧
  (∀ i j p, ∃! t, KSPaths.crossesAt X i j p t) ∧
  (∀ p i, ∃! t, KSPaths.endsAt X p i t) ∧
  (∀ m z n (w : Cell n), left X m z w ∧ right X m z w)

theorem checked : actual X :=
  ⟨KSPaths.located X,KSPaths.present X,KSPaths.paired X,KSPaths.dualPaired X,
    (KSPaths.determined X).1,(KSPaths.determined X).2.1,(KSPaths.determined X).2.2,
    fun m z _ w => ⟨leftVerified X m z w,rightVerified X m z w⟩⟩

theorem all :
    (∃ B : KSReceipt.Tables, KSDg.tested B ∧ ∀ j, actual (B j)) ∧
    (∀ B : KSReceipt.Tables, KSDg.tested B ∧ ∀ j, actual (B j)) := by
  obtain ⟨B,h⟩ := KSDg.all.1
  exact ⟨⟨B,h,fun _ => checked _⟩,fun W => ⟨KSDg.all.2.1 W,fun _ => checked _⟩⟩

end
end KSPush