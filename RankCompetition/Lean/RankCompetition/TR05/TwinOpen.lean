module

public import RankCompetition.TR05.TwinPlane
public import RankCompetition.TR05.TwinPoly

/-!
Realize all tests on a single tuple of matrix points with
independently chosen velocities. The nonzero minor for each
test can be constructed in its own coordinate system.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

namespace Frame
variable [Fintype A] [Fintype B] [Fintype I] [Fintype L]
  (s : Frame A B I) (e : I ⊕ L ≃ D)

theorem poly (w : PlaneData A B I L) : PMap (fun z => s.plane e z w) := by
  have hp (d : D) : PMap (fun z : D → Node A B => z d) :=
    PMap.linear (show (D → Node A B) →ₗ[ℝ] Node A B from LinearMap.proj d)
  refine PMap.prod ?_ (PMap.const (fun i => s.gauge i (w.1 i)))
  apply poly_pi
  rintro ⟨b,x,y⟩
  exact (IsPoly.sum univ
    (z:=fun i (z : D → Node A B) => entry (z (e (.inl i))) (w.1 i) (rise (s.w i) b)
      (w.2.1 i b) x y)
    (fun i _ => entry_poly (hp (e (.inl i))) (PMap.const (rise (s.w i) b)) (w.1 i) (w.2.1 i b) x y)).add
    (IsPoly.sum univ (z:=fun l (z : D → Node A B) => radial (z (e (.inr l))) (w.2.2 l b) x y)
      (fun l _ => radial_poly (hp (e (.inr l))) (w.2.2 l b) x y))

variable [Nonempty B]

theorem general (h : 2 * Fintype.card L +
    Fintype.card I * (Fintype.card A + Fintype.card B) ≤
      Fintype.card A * Fintype.card B) :
    General (fun z => Function.Injective (s.plane e z)) := by
  obtain ⟨T⟩ := s.pack (L:=L) h
  exact general_injective _ (s.poly e) (s.trial e T)

end Frame

end RankCompetition.TR05.Twin
