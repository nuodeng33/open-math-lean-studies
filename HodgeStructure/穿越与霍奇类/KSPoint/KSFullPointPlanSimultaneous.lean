import KSFullProductEndAll

namespace KSPointPlan
open KSTag KSSeed
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter (Vertex)
open KSGrid (Labels Node shape)
open KSOuter.Atlas (Base Eight)
open KSOctet (space)
open KSVisibleProduct (join subset)
open scoped KSTag

/-- The two independent double-support conditions on either fourfold
can be realized simultaneously for every prescribed common label. -/
def simultaneous : Bool → Mark → (Four → Surface)
  | false,(u,v) => ![center (u+v),v-center (u+v),u-center (u+v),center (u+v)]
  | true,(u,v) => ![v,v-u,-v,u-v]

theorem matching (b k : Bool) (m : Mark) :
    observe b k .both (simultaneous b m)=m := by
  obtain ⟨u,v⟩ := m
  have h := centerEq (u+v)
  cases b <;> cases k <;> apply Prod.ext <;>
    simp [observe,first,pivot,second,simultaneous]
  · calc
      _ = center (u+v)+center (u+v)-v := by abel
      _ = u := by rw [h];abel
  calc
    _ = center (u+v)+center (u+v)-u := by abel
    _ = v := by rw [h];abel

def location (b : Bool) (u : KSGrid.All (extra b)) : Base Four :=
  simultaneous b (both b u)

theorem paired (b k : Bool) (u : KSGrid.All (extra b)) :
    location b u ∈ side b k .both u :=
  matching b k _

theorem regionAt (b : Bool) (u : KSGrid.All (extra b)) (i : Vertex) :
    location b u ∈ region b i (KSTag.read b i u) := by
  fin_cases i
  · exact baseSide b false u _
  · exact baseSide b false u _
  · exact toFirst b false u (paired b false u)
  · exact toFirst b true u (paired b true u)
  · exact toSecond b true u (paired b true u)
  · exact toSecond b false u (paired b false u)
  · exact paired b false u
  exact paired b true u

end
end KSPointPlan