module

public import RankCompetition.TR05.JetPlaneOpen
public import RankCompetition.TR05.TwinControl

/-!
The three-mode tangent map with a fixed pair of normalization coordinates at each position.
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

abbrev Positions (A B C D : Type) := (D → Point A B) × (D → C → ℝ)
variable [Fintype D] (G : Coordinates A B I) (f : D → I)

def total (z w : Positions A B C D) (c : C) (a : A) (b : B) :=
  ∑ d, cell (z.1 d) (w.1 d) (z.2 d c) (w.2 d c) a b

def block (z : Positions A B C D) :
    Positions A B C D →ₗ[ℝ] (C × A × B → ℝ) × (D → ℝ × ℝ) where
  toFun w := (fun k => total z w k.1 k.2.1 k.2.2, fun d => G.pivots (f d) (w.1 d))
  map_add' x y := by
    apply Prod.ext
    · funext u
      simp only [total,Prod.fst_add,Prod.snd_add,Pi.add_apply,cell_add,sum_add_distrib]
    rfl
  map_smul' t v := by
    apply Prod.ext
    · funext u
      simp only [total,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,cell_scale,
        RingHom.id_apply,mul_sum]
    rfl

theorem block_poly [Fintype A] [Fintype B] [Fintype C] (v : Positions A B C D) :
    PMap (fun z => block G f z v) := by
  refine PMap.prod ?_ (PMap.const (fun d => G.pivots (f d) (v.1 d)))
  apply poly_pi
  rintro ⟨c,a,b⟩
  refine IsPoly.sum univ (z:=fun d (z : Positions A B C D) =>
    cell (z.1 d) (v.1 d) (z.2 d c) (v.2 d c) a b) ?_
  intro d _
  have h₁ : PMap (fun z : Positions A B C D => z.1 d) := (PMap.proj d).comp PMap.fst
  have h₂ : PMap (fun z : Positions A B C D => z.2 d) := (PMap.proj d).comp PMap.snd
  exact cell_poly h₁ (h₂ (LinearMap.proj c)) _ _ _ _

end Plane

end RankCompetition.TR05.Jet
