import KSFullPathsEqual

namespace KSPush
open KSUnary KSOperator KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (grid Lift Cell sector)
open KSDeck (V Γ)
open KSDg (stream)
variable {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    {U : KSDeck.System A} {W : KSDeck.System B} {Z : KSDeck.System C}

variable (T : Lift U) (m : Γ) (z : V)

/-- Read all slots in the physical frame at the translated lift. -/
def read (t : (grid A).Total) {n : ℕ} (w : Cell n) : Both A :=
  fun i j => (T.place m (t n (m,w) i j)).val (sector m z)

theorem slots (t : (grid A).Total) {n : ℕ} (w : Cell n) :
    read T m z t w = fun i j => T.U (m,0) z (KSCell.take t w m z i j) := by
  funext i j
  exact T.placed _ _ _

def carries {b : Bool} (x : Arrow (pair U.data b)) (F : Word → Box A) :=
  ∀ s i, F s i = T.U (m,0) z (stream x m z s i)

open KSSeed (Period)
open KSSheet (raw tracks)
open KSSingle (move mark transfer Lifted)

def single (s t : Fin 6) (b c : Bool) {F : V → A}
    (x : Lifted c T F) (w : Word) : Box A :=
  fun i => (raw T c x.val i (transfer s t ∘ w) (mark b (m,0))).val (move s t (sector m z))

theorem onSingle {U' : KSDeck.System A} (P : Lift U') {s t : Fin 6} {b c : Bool} {F : V → A} {G : V → A}
    {x : Lifted c P G} {y : KSArrow.Realization U b F} (h : tracks P T s t b c x y) :
    carries T m z y.val (single P m z s t b c x) :=
  fun w i => (h i w m z).symm

end
end KSPush