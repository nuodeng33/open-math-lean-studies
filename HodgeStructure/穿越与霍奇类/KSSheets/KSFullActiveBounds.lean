import KSFullActiveOne

namespace KSActive
open KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSSeed (Period)
open KSDeck (Γ)
variable {J : Type} {A B : Type} [CommRing A] [CommRing B]

variable (p : V) (b : Bool)

theorem oneTest {m : Period} (h : m ∈ labels p b) (x : Box (R Period))
    (k : D (singlePair p b) x=0) :
    (∃ y, D (singlePair p b) y=x) ↔ ideal (current b) (proj m (x 3)) := by
  constructor
  · rintro ⟨u,rfl⟩
    have v := Dideal (current b) (once (pull m) u)
    rw [←localD p b h,←pullD] at v
    rwa [←localD p b h]
  intro a
  obtain ⟨u,v⟩ := oneLift p b h x k
  obtain ⟨w,r⟩ := (KSKoszul.quotient _ _).mpr a
  have z := congrArg (once (push m)) r
  rw [←localD _ _ h,pushD,onceBottom] at z
  refine ⟨u + once (push m) w,?_⟩
  rw [plusD,z]
  exact v.symm

theorem singleZero (x : Box (R Period)) (k : D (singlePair p b) x=0) :
    (∃ y, D (singlePair p b) y=x) ↔
      ∀ m ∈ labels p b, ideal (current b) (proj m (x 3)) := by
  refine ⟨fun q _ h => (oneTest _ _ h x k).mp q,fun t => ?_⟩
  by_cases r : (labels p b).Nonempty
  · obtain ⟨m,h⟩ := r
    exact (oneTest _ _ h _ k).mpr (t _ h)
  exact away _ _ r _ k

theorem oneAll (x : Box (KSSummand.Small Period (R Period))) (k : D (singlePair p b) x=0) :
    (∃ y, D (singlePair p b) y=x) ↔
      ∀ m ∈ labels p b, ideal (current b) (proj m (x 3).val) := by
  rw [←KSSummand.oneBounds _ _ _ k]
  exact singleZero p b _ (by rw [←KSHomotopy.onceD,k,map_zero])

end
end KSActive