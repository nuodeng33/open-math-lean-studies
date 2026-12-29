module

public import RankCompetition.TR05.JetPlaneTrial

/-!
The nonsingular local configurations occupy polynomial open sets in the same spatial data.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Plane
open RankCompetition.TR05.Group
variable {A B C I L J D : Type}

theorem radial_poly {X : Type} [AddCommGroup X] [Module ℝ X] {z : X → Point A B}
    (hz : PMap z) (a : A) (b : B) : IsPoly (fun x => value (z x) a b) :=
  ((PMap.fst.comp hz) (LinearMap.proj a)).mul ((PMap.snd.comp hz) (LinearMap.proj b))

theorem cell_poly {X : Type} [AddCommGroup X] [Module ℝ X] {z : X → Point A B}
    {t : X → ℝ} (hz : PMap z) (ht : IsPoly t) (v : Point A B)
    (w : ℝ) (a : A) (b : B) : IsPoly (fun x => cell (z x) v (t x) w a b) := by
  have h₁ := (PMap.fst.comp hz) (LinearMap.proj a)
  have h₂ := (PMap.snd.comp hz) (LinearMap.proj b)
  exact ((IsPoly.const w).mul (radial_poly hz a b)).add (ht.mul
    (((IsPoly.const (v.1 a)).mul h₂).add (h₁.mul (.const _))))

namespace Coordinates
variable (G : Coordinates A B I) {P : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype L]

theorem poly (o : I ⊕ L ≃ D) (v : Motion A B I L) :
    PMap (fun z => G.test o z v) := by
  have hp (d : D) : PMap (fun z : D → Point A B => z d) := PMap.proj d
  refine PMap.prod ?_ (PMap.const (fun i => G.pivots i (v.1 i)))
  apply poly_pi
  rintro ⟨d,a,b⟩
  exact (IsPoly.sum univ
    (z:=fun i (z : D → Point A B) =>
      cell (z (o (.inl i))) (v.1 i) (G.coeff i d) (v.2.1 i d) a b)
    (fun i _ => cell_poly (hp _) (.const _) _ _ _ _)).add
    (IsPoly.sum univ (z:=fun i (z : D → Point A B) =>
      v.2.2 i d * value (z (o (.inr i))) a b)
      (fun i _ => (IsPoly.const _).mul (radial_poly (hp _) a b)))

theorem general (o : I ⊕ L ≃ D) (e : P × Bool ↪ I) (g : L ↪ G.Avail P) :
    General (fun z => Function.Injective (G.test o z)) :=
  general_injective _ (G.poly o) (G.trial_full e o g)

end Coordinates

end Plane

end RankCompetition.TR05.Jet
