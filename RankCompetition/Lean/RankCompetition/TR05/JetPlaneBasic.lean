module

public import RankCompetition.TR05.TwinSchedule

/-!
An ordinary tangent test in a pair of coefficient rows. Both spatial factors vary without a pivot constraint at this stage.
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

abbrev Point (A B : Type) := (A → ℝ) × (B → ℝ)
abbrev Motion (A B I L : Type) :=
  (I → Point A B) × (I → Bool → ℝ) × (L → Bool → ℝ)

def value (z : Point A B) (a : A) (b : B) := z.1 a * z.2 b

def change (z v : Point A B) (a : A) (b : B) := v.1 a * z.2 b + z.1 a * v.2 b

def cell (z v : Point A B) (u w : ℝ) (a : A) (b : B) := w * value z a b + u * change z v a b

theorem cell_add (z v v' : Point A B) (u w w' : ℝ) (a : A) (b : B) :
    cell z (v+v') u (w+w') a b = cell z v u w a b + cell z v' u w' a b := by
  simp [cell,change]
  ring

theorem cell_scale (z v : Point A B) (u w d : ℝ) (a : A) (b : B) :
    cell z (d • v) u (d*w) a b = d * cell z v u w a b := by
  simp [cell,change]
  ring

structure Coordinates (A B I : Type) where
  x : I ↪ A
  y : I ↪ B
  slope : I ↪ ℝ

namespace Coordinates
variable (G : Coordinates A B I)

def coeff (i : I) (k : Bool) : ℝ := if k then G.slope i else 1

def pivots (i : I) (v : Point A B) := (v.1 (G.x i),v.2 (G.y i))

def center (i : I) : Point A B := (Twin.spike (G.x i),Twin.spike (G.y i))

variable [Fintype I] [Fintype L]

def test (e : I ⊕ L ≃ D) (z : D → Point A B) :
    Motion A B I L →ₗ[ℝ] (Bool × A × B → ℝ) × (I → ℝ × ℝ) where
  toFun w :=
    (fun k => (∑ i, cell (z (e (.inl i))) (w.1 i) (G.coeff i k.1) (w.2.1 i k.1) k.2.1 k.2.2)
      + ∑ l, w.2.2 l k.1 * value (z (e (.inr l))) k.2.1 k.2.2,
      fun i => G.pivots i (w.1 i))
  map_add' u v := by
    apply Prod.ext
    · funext k
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,cell_add,add_mul,sum_add_distrib]
      abel
    rfl
  map_smul' d v := by
    apply Prod.ext
    · funext k
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,cell_scale,
        RingHom.id_apply,mul_add,mul_sum,mul_assoc]
    rfl

end Coordinates

end Plane

end RankCompetition.TR05.Jet
