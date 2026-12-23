module

public import StructureCompetition.Intrinsic.Obstacles

/-! A finite ambient height rule for every semialgebraic subset, without local closedness. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev SignVector (S : Finset (PolyRing E)) := ↥S → Bool × Bool

def signs (S : Finset (PolyRing E)) (x : E) : SignVector S := fun p =>
  (decide (0 < point x p.val),decide (0 < -point x p.val))

omit [FiniteDimensional ℝ E] in
lemma agrees_of_signs {S : Finset (PolyRing E)} {x y : E} (h : signs S x = signs S y) :
    Agrees S (point x) (point y) := by
  intro p hp
  have both := congrFun h ⟨p,hp⟩
  simp only [signs,Prod.mk.injEq,decide_eq_decide,neg_pos] at both
  exact both

lemma sign_obstacle (S : Finset (PolyRing E)) (a : SignVector S) :
    Obstacle (fun x => signs S x = a) := by
  have each (p : ↥S) : Obstacle (fun x => signs S x p = a p) := by
    have hp : Scalar (fun x : E => point x p.val) :=
      Scalar.polynomial (f := p.val.val) p.val.property
    have hn : Scalar (fun x : E => -point x p.val) := by
      simpa only [zero_sub] using (Scalar.constant 0).sub hp
    refine ((Obstacle.prescribed hp (a p).1).and
      (Obstacle.prescribed hn (a p).2)).congr fun x => ?_
    exact ⟨fun t => Prod.ext t.1 t.2,fun t => ⟨congrArg Prod.fst t,congrArg Prod.snd t⟩⟩
  exact (Obstacle.family (p := fun p x => signs S x p = a p) each).congr
    fun _ => ⟨funext,congrFun⟩

def Definable {ι : Type*} (c : HeightRule E ι) :=
  (∀ i, Scalar (c.r i)) ∧ ∀ i, Scalar (c.h i)

theorem height_presentation {M : Set E} (h : Semi (fun x => x ∈ M)) :
    ∃ (ι : Type) (_ : Finite ι) (c : HeightRule E ι), Definable c ∧ c.domain = M := by
  classical
  obtain ⟨S,hS⟩ := h
  let bad := {v : SignVector S | ∃ x ∉ M, signs S x = v}
  have all (v : ↥bad) := sign_obstacle S v.val
  unfold Obstacle at all
  choose r u sr su nr nu cap test using all
  let c : HeightRule E ↥bad := ⟨r,u,fun i => (sr i).cont,fun i => (su i).cont,nr,nu,cap⟩
  refine ⟨↥bad,inferInstance,c,⟨sr,su⟩,?_⟩
  ext x
  constructor
  · intro hx
    by_contra hn
    let v : ↥bad := ⟨signs S x,x,hn,rfl⟩
    have hh := (test v x).mp rfl
    exact hh.2.ne' (hx v hh.1)
  intro hx v he
  refine le_antisymm (le_of_not_gt fun pos => ?_) (nu v x)
  have eq := (test v x).mpr ⟨he,pos⟩
  obtain ⟨y,hy,hv⟩ := v.property
  exact hy ((hS x y (agrees_of_signs (eq.trans hv.symm))).mp hx)

end
end StructureCompetition.Intrinsic
