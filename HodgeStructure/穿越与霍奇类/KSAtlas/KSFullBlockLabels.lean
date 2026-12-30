import KSFullLaneDetect

namespace KSBlock
open KSKoszul KSSplice
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (reset)
open KSSeed (Period)
open KSSingle (coords mark)
open KSLane (signed total)
variable {X Y Z A : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
variable (z : V) (b : Bool)

def label (m : Γ) := mark b (m,0)
def index (k : Period) : Γ := if b then (0,k) else (k,0)
def joint (i j : Period) : Γ := if b then (j,i) else (i,j)

theorem back (i : Period) : label b (index b i) = i := by cases b <;> rfl
theorem col (i j : Period) : label (!b) (joint b i j) = j := by cases b <;> rfl
theorem row (i j : Period) : label b (joint b i j) = i := by cases b <;> rfl
theorem all (m : Γ) : joint b (label b m) (label (!b) m) = m := by cases b <;> rfl

def depends (u : Γ → A) := ∀ m n, label b m=label b n → u m=u n

theorem single [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    {U : KSDeck.System A} (T : KSPlane.Lift U) (s t : Fin 6) (c : Bool) {F : V → A}
    (x : KSSingle.Lifted c T F) :
    depends b (fun m => KSPush.single T m (reset m z) s t b c x) := by
  intro m n h
  funext w i
  simp only [KSPush.single,KSPlane.sectorReset]
  rw [show mark b (m,0) = mark b (n,0) from h]

theorem stable (u : Γ → A) (h : depends b u) (m : Γ) : u (index b (label b m)) = u m :=
  h _ _ (back _ _)

def residual (m : Period) := coords b z - KSSeed.displacement m

theorem normal (m : Γ) : coords b (reset m z) = residual z b (label b m) :=
  KSUniform.physical _ _ _

abbrev stage := KSBar.Group (Both ℂ)
abbrev singleBar (X : Type) [AddCommGroup X] := KSBar.Group (Box X)

def doubleD (m : Γ) :=
  (KSShift.two ℂ (coords false (reset m z)) (coords true (reset m z))).D

def oneD (X : Type) [AddCommGroup X] [Module ℂ X] (m : Period) :=
  (KSShift.one X (residual z b m)).D

def defaultD (X : Type) [AddCommGroup X] := (KSShift.plain X).D

end
end KSBlock