import KSFullInvolution

namespace KSLocal
open KSKoszul
variable {T I R : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I] [CommRing R]

def onLeft (G : PairBox I R) : PairBox I R →ₗ[R] FourBox I R where
  toFun F := outer F G
  map_add' := by intro F H; funext i j k l; simp [outer,add_mul]
  map_smul' := by intro r F; funext i j k l; simp [outer,mul_assoc]

def onRight (F : PairBox I R) : PairBox I R →ₗ[R] FourBox I R where
  toFun := outer F
  map_add' := by intro G H; funext i j k l; simp [outer,mul_add]
  map_smul' := by intro r G; funext i j k l; simp [outer,mul_left_comm]

namespace Reflection

variable (L : Reflection T I R) (v : Chart T)

/-- The two Boolean indices choose respectively H₁ or H₄, H₂ or H₃.
The first Boolean of a route chooses P or P'. -/
def enter : Bool → Bool → PairBox I R →ₗ[R] FourBox I R
 | false, false => onLeft (L.θ v.w)
 | false, true => onRight 1
 | true, false => (onRight 1).comp (LinearMap.mulRight R (L.θ v.a))
 | true, true => (onLeft (L.θ v.d)).comp (LinearMap.mulRight R (L.θ v.b))

def leave : Bool → Bool → FourBox I R →ₗ[R] PairBox I R
 | false, j => absorb j
 | true, false => absorb false
 | true, true => (LinearMap.mulRight R (L.θ (-v.a))).comp
      ((LinearMap.mulLeft R (L.θ v.w)).comp (absorb true))

def via (p i j : Bool) := (L.leave v p j).comp (L.enter v p i)

def which : Bool → Bool → Fin 6
 | false,false => 0
 | false,true => 1
 | true,false => 2
 | true,true => 3

theorem agree (i j : Bool) (h : v.meets (which i j)) :
    L.via v false i j = L.via v true i j := by
  apply LinearMap.ext
  intro F
  cases i <;> cases j
  · exact (L.cross₁₂ v h F).1
  · exact (L.cross₁₃ v h F).1
  · exact (L.cross₄₂ v h F).1
  · exact (L.cross₄₃ v h F).1

theorem hitsOne (p i j : Bool) (h : v.meets (which i j)) :
    ∃ F : PairBox I R, L.via v p i j F = 1 := by
  suffices k : ∃ F : PairBox I R, L.via v false i j F = 1 by
    cases p
    · exact k
    · rwa [←L.agree v i j h]
  cases i <;> cases j
  · exact ⟨L.θ (-v.w), (L.cross₁₂ v h _).2.trans (L.inverse v.w)⟩
  · exact ⟨L.θ (-v.w), (L.cross₁₃ v h _).2.trans (L.coherence v.w)⟩
  · exact ⟨1,(L.cross₄₂ v h _).2⟩
  · exact ⟨1,(L.cross₄₃ v h _).2⟩

theorem summandsDifferential (f g : R × R) (p i j : Bool) (x : Box (PairBox I R)) :
    L.enter v p i (D f x 0) = 0 ∧
    D g (bottom (L.leave v p j (L.enter v p i (x 0)))) = 0 ∧
    bottom (L.leave v p j (L.enter v p i (x 0))) = top (L.via v p i j) x :=
  ⟨upperArrow _ _ _,unitArrow _ _ _,composition _ _ _⟩

theorem signedZero (i j : Bool) (h : v.meets (which i j)) :
    top (L.via v false i j) - top (L.via v true i j) = 0 := by
  rw [L.agree v i j h,sub_self]

theorem nonzero {K : Type*} [CommRing K] [Nontrivial K]
    (π : R →+* K) (f g : R × R) (hf : π f.1 = 0 ∧ π f.2 = 0)
    (hg : π g.1 = 0 ∧ π g.2 = 0) (k : I) (p i j : Bool) (h : v.meets (which i j)) :
    ¬∃ B : Box (PairBox I R) →ₗ[R] Box (PairBox I R),
      deriv f g B = top (L.via v p i j) := by
  rw [allBoundaries]
  obtain ⟨F,hF⟩ := L.hitsOne v p i j h
  rintro ⟨a,b,c,d,e⟩
  have u := congrArg (fun Q : Module.End R (PairBox I R) => π (Q F k k)) e
  simp [hF,hf.1,hf.2,hg.1,hg.2] at u

end Reflection
end KSLocal
