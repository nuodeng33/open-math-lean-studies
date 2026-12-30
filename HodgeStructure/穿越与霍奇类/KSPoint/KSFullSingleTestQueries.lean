import KSFullSingleTestThreshold

namespace KSSingleTest
open CategoryTheory KSProductEnd KSPointUpper KSPointMiss
open scoped Matrix Manifold ContDiff
noncomputable section

open KSReceipt (Tables)
open KSPointPlan (sites count source)
open KSGrid (Labels)
open KSOctet (space)
open KSVisibleProduct (subset)
open scoped KSTag KSOctet KSRealStalk KSSlit
variable (D : Tables) {J : Type} [Fintype J]

open KSJointCuts (stalk)

abbrev Answer (z : space) := (stalk z).obj Whole ⟶ (stalk z).obj (Whole⟦(1:ℤ)⟧)

/-- The response contains the full derived morphism. The next location
is allowed to depend on that response. -/
inductive Tree : Type 2
  | stop (b : Bool)
  | ask (z : space) (next : Answer z → Tree)

def result (f : Arrow) : Tree → Bool
  | .stop b => b
  | .ask z next => result f (next ((stalk z).map f))

def path (f : Arrow) : Tree → List space
  | .stop _ => []
  | .ask z next => z :: path f (next ((stalk z).map f))

def sound (t : Tree) := ∀ f, admissible f → result f t=true → stableTest f

theorem replay (f g : Arrow) (t : Tree)
    (h : ∀ z ∈ path f t, (stalk z).map f=(stalk z).map g) :
    result f t=result g t ∧ path f t=path g t := by
  induction t with
  | stop b => exact ⟨rfl,rfl⟩
  | ask z next ih =>
    have e := h z (List.mem_cons_self ..)
    have q := ih ((stalk z).map f) (fun p m => h p (List.mem_cons_of_mem _ m))
    rw [result,result,path,path,←e,q.1,q.2]
    exact ⟨rfl,rfl⟩

end
end KSSingleTest