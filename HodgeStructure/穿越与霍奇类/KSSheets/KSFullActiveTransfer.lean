import KSFullSummandDeformation

namespace KSActive
open KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSSeed (Period)
open KSDeck (Γ)
variable {J : Type} {A B : Type} [CommRing A] [CommRing B]

def once (F : A →+ B) : Box A →+ Box B where
  toFun x i := F (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def pairMap (F : A →+ B) : Both A →+ Both B where
  toFun x i := once F (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem onceD (F : A →+ B) (u : A × A) (v : B × B)
    (a : ∀ x, F (u.1*x)=v.1*F x) (b : ∀ x, F (u.2*x)=v.2*F x) (x : Box A) :
    once F (D u x) = D v (once F x) := by
  funext i
  fin_cases i <;> simp [once,D,map_sub,a,b]

theorem twoD (F : A →+ B) (u w : A × A) (v t : B × B)
    (a : ∀ x, F (u.1*x)=v.1*F x) (b : ∀ x, F (u.2*x)=v.2*F x)
    (c : ∀ x, F (w.1*x)=t.1*F x) (d : ∀ x, F (w.2*x)=t.2*F x)
    (x : Both A) : pairMap F (product u w x) = product v t (pairMap F x) := by
  have r (y : Box A) : once F (u.1 • y) = v.1 • once F y := funext fun _ => a _
  have s (y : Box A) : once F (u.2 • y) = v.2 • once F y := funext fun _ => b _
  funext i
  change once F (product u w x i) = _
  fin_cases i <;> simp [product,r,s,onceD F w t c d]
  all_goals rfl

theorem onceBottom (F : A →+ B) (t : A) : once F (bottom t) = bottom (F t) := by
  funext i
  fin_cases i <;> simp [once,bottom]

theorem pairBottom (F : A →+ B) (t : A) :
    pairMap F (bottom (bottom t)) = bottom (bottom (F t)) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [once,pairMap,bottom]

end
end KSActive