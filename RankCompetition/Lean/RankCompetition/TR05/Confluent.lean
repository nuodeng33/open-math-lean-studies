module

public import RankCompetition.TR05.HigherRows
public import RankCompetition.TR05.GrowthBlocks

/-!
One set of parameter slots describes separated pairs and collisions.
An auxiliary coordinate records the one scalar omitted at a collision.
The unaugmented map takes values in the tensor coefficient space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}


abbrev Pt (K : Type) := K → ℝ
abbrev Tang (K : Type) := ℝ × Pt K
abbrev Duo (K : Type) := Tang K × Tang K
abbrev Nodes (P Y K : Type) := (P → Pt K × Pt K) × (Y → Pt K)
abbrev Weights (P Y K : Type) := (P → Duo K) × (Y → Tang K)

variable (C : Chart K Q)

def tangent (x : Pt K) : Tang K →ₗ[ℝ] (Q → ℝ) where
  toFun z := z.1 • C.val x + C.der x z.2
  map_add' a b := by simp [add_smul];abel
  map_smul' a b := by simp [smul_add,smul_smul]

def polar (x v : Pt K) : Pt K →ₗ[ℝ] (Q → ℝ) where
  toFun w := C.hess x v w
  map_add' a b := by
    ext q
    simp [hess,dd,Chart.d,add_mul,sum_add_distrib,mul_add]
  map_smul' a b := by
    ext q
    simp only [hess,dd,Chart.d,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

def doublet (x : Pt K × Pt K) : Duo K →ₗ[ℝ] (Q → ℝ) :=
  (tangent C x.1).coprod ((polar C x.1 x.2).comp (LinearMap.snd ℝ _ _))

def splitpair (x : Pt K × Pt K) : Duo K →ₗ[ℝ] (Q → ℝ) :=
  (tangent C x.1).coprod (tangent C (x.1+x.2))

def cubic (x : Pt K × Pt K) (q : Q) : ℝ :=
  third (C.mask q) x.1 x.2 x.2 x.2

theorem tangent_apply (x : Pt K) (z : Tang K) :
    tangent C x z = z.1 • C.val x + C.der x z.2 := rfl

theorem doublet_apply (x : Pt K × Pt K) (z : Duo K) :
    doublet C x z = tangent C x.1 z.1 + C.hess x.1 x.2 z.2.2 := rfl

theorem splitpair_apply (x : Pt K × Pt K) (z : Duo K) :
    splitpair C x z = tangent C x.1 z.1 + tangent C (x.1+x.2) z.2 := rfl

variable {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]

def block (S : Finset P) (z : Nodes P Y K) (i : P) :
    Duo K →ₗ[ℝ] (Q → ℝ) :=
  if i ∈ S then doublet C (z.1 i) else splitpair C (z.1 i)

def columns (S : Finset P) (z : Nodes P Y K) :
    Weights P Y K →ₗ[ℝ] (Q → ℝ) where
  toFun w := (∑ i, block C S z i (w.1 i)) + ∑ i, tangent C (z.2 i) (w.2 i)
  map_add' a b := by simp [sum_add_distrib];abel
  map_smul' a b := by simp [smul_sum,smul_add]

def marks (S : Finset P) : Weights P Y K →ₗ[ℝ] (P → ℝ) where
  toFun w i := if i ∈ S then (w.1 i).2.1 else 0
  map_add' u v := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' c u := by ext i; by_cases h : i ∈ S <;> simp [h]

def augmented (S : Finset P) (z : Nodes P Y K) :
    Weights P Y K →ₗ[ℝ] (Q → ℝ) × (P → ℝ) :=
  (columns C S z).prod (marks S)

def Good (S : Finset P) (z : Nodes P Y K) := Function.Injective (augmented C S z)

theorem columns_apply (S : Finset P) (z : Nodes P Y K) (w : Weights P Y K) :
    columns C S z w = (∑ i, block C S z i (w.1 i)) + ∑ i, tangent C (z.2 i) (w.2 i) := rfl

theorem augmented_apply (S : Finset P) (z : Nodes P Y K) (w : Weights P Y K) :
    augmented C S z w = (columns C S z w,marks S w) := rfl

end RankCompetition.TR05.Confluence
