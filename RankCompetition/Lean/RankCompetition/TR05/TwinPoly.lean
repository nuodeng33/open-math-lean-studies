module

public import RankCompetition.TR05.TwinMotion

/-!
Polynomial dependence on the raw matrix data and on both
coefficient vectors, without requiring any pivot coordinates
to be nonzero.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

variable {X : Type} [AddCommGroup X] [Module ℝ X]
    {f : X → Node A B} {g : X → Coeff}

theorem radial_poly (hf : PMap f) (h : Coeff) (x : A) (y : B) :
    IsPoly (fun z => radial (f z) h x y) := by
  have h₁ := (PMap.fst.comp (PMap.fst.comp hf)) (LinearMap.proj x)
  have h₂ := (PMap.snd.comp (PMap.fst.comp hf)) (LinearMap.proj x)
  have h₃ := (PMap.fst.comp (PMap.snd.comp hf)) (LinearMap.proj y)
  have h₄ := (PMap.snd.comp (PMap.snd.comp hf)) (LinearMap.proj y)
  exact ((IsPoly.const h.1).mul (h₁.mul h₃)).add
    ((IsPoly.const h.2).mul ((h₂.mul h₃).add (h₁.mul h₄)))

theorem entry_poly (hf : PMap f) (hg : PMap g)
    (w : Node A B) (h : Coeff) (x : A) (y : B) :
    IsPoly (fun z => entry (f z) w (g z) h x y) := by
  have h₁ := (PMap.fst.comp (PMap.fst.comp hf)) (LinearMap.proj x)
  have h₂ := (PMap.snd.comp (PMap.fst.comp hf)) (LinearMap.proj x)
  have h₃ := (PMap.fst.comp (PMap.snd.comp hf)) (LinearMap.proj y)
  have h₄ := (PMap.snd.comp (PMap.snd.comp hf)) (LinearMap.proj y)
  have a := hg (LinearMap.fst ℝ _ _)
  have b := hg (LinearMap.snd ℝ _ _)
  have ht : IsPoly (fun z => first (f z) w x y) :=
    ((IsPoly.const _).mul h₃).add (h₁.mul (.const _))
  have hs : IsPoly (fun z => second (f z) w x y) :=
    ((((IsPoly.const _).mul h₃).add (h₁.mul (.const _))).add
      ((IsPoly.const _).mul h₄)).add (h₂.mul (.const _))
  exact ((radial_poly hf h x y).add (a.mul ht)).add (b.mul hs)

end RankCompetition.TR05.Twin
