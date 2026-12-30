import KSFullSingleCut

namespace KSSingle
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift)
open KSDeck (Γ Sec V Slot Data input slots)
open KSSeed
open KSLocal (Reflection)
open KSUnary (Arrow Action)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]

def stay {W : KSDeck.System A} {T : Lift W} {b : Bool} {F : V → A} (s : Fin 6)
    (x : Lifted b T F) : KSArrow.Realization W b F :=
  select s s b b rfl (matchesSelf T s) (fun z => by rw [self]) x

theorem mainNonzero {W : KSDeck.System A} {T : Lift W} {b : Bool} {F : V → A}
    (s : Fin 6) (x : Lifted b T F)
    (p : (KSUnary.pair W.data b).nonzero (stay s x).val.a) :
    (system b T).nonzero x.val.a :=
  reflect (pull s s b b rfl (matchesSelf T s)) p

namespace Twelve
variable {L : LatticeMap} (s : Twelve L)

def middle (i j p : Bool) : KSArrow.Middle L i j p :=
  let k := Reflection.which i j
  ⟨select k 4 false i ((KSArrow.firstMixed i j).trans (KSArrow.firstEdge i).symm)
    (enteringMove L k 4 p i) (enterRestrict L k 4 p i) (s.enter p i),
    select k 5 true j ((KSArrow.lastMixed i j).trans (KSArrow.lastEdge j).symm)
     (leavingMove L k 5 p j) (leaveRestrict L k 5 p j) (s.leave p j)⟩

def opening (p i : Bool) : KSArrow.Opening L p i := by
  cases i
  · exact ⟨stay 4 (s.fromR false),stay 4 (s.enter p false)⟩
  exact ⟨stay 4 (s.fromR true),stay 4 (s.enter p true)⟩

def closing (p i : Bool) : KSArrow.Closing L p i :=
  ⟨stay 5 (s.leave p i),stay 5 (s.toR i)⟩

theorem before (p i : Bool) :
    (system (!i) (KSPlane.incoming L (KSPlane.admissible 4) i)).nonzero (s.fromR i).val.a ∧
    (system i (entering L 4 p i)).nonzero (s.enter p i).val.a := by
  have t := KSArrow.firstFull L p i (s.opening p i)
  cases i
  · exact ⟨mainNonzero 4 _ t.1,mainNonzero 4 _ t.2.1⟩
  exact ⟨mainNonzero 4 _ t.1,mainNonzero 4 _ t.2.1⟩

theorem after (p i : Bool) :
    (system i (leaving L 5 p i)).nonzero (s.leave p i).val.a ∧
    (system (!i) (KSSingle.closing L i)).nonzero (s.toR i).val.a := by
  have t := KSArrow.lastFull L p i (s.closing p i)
  exact ⟨mainNonzero 5 _ t.1,mainNonzero 5 _ t.2.1⟩

end Twelve

end
end KSSingle