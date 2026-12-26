module

public import RankCompetition.TR05.GrowthNormalized

/-!
Translate the independent logarithmic columns to ordinary derivative
blocks. These tests allow several ordinary summands to use a single
coefficient row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

open Block
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}
    {I K Q : Type} {D : Type} [AddCommGroup D] [Module ℝ D]


abbrev Piece (K : Type) := ℝ × (K → ℝ)

def tang (C : Chart K Q) (x : K → ℝ) : Piece K →ₗ[ℝ] (Q → ℝ) where
  toFun z := z.1 • C.val x + C.der x z.2
  map_add' u v := by simp [add_smul];abel
  map_smul' a v := by simp [smul_add,smul_smul]

def family (C : Chart K Q) (J : Finset I) (x : I → K → ℝ) :
    (J → Piece K) →ₗ[ℝ] (Q → ℝ) where
  toFun v := ∑ i : J, tang C (x i) (v i)
  map_add' u v := by simp [sum_add_distrib]
  map_smul' a v := by simp [smul_sum]

variable (p : Full n) (J : Finset I)

theorem joint_injective (B : D →ₗ[ℝ] (Cell n S → ℝ)) (hi : Function.Injective B)
    (m : ℕ) (h : ∀ j < m, j * (Fintype.card (Coord p S) + 1) < Fintype.card (Cell n S))
    (hj : J.card + Fintype.card (Coord p S) ≤ m)
    (hs : J.card + finrank ℝ D ≤ m) :
    ∃ y : I → Coord p S → ℝ,
      Function.Injective (B.coprod (family (chart p S) J y)) := by
  obtain ⟨x,hx,hf,he⟩ := ample p (k:=J.card) B.range m h hj
    (by rw [LinearMap.finrank_range_of_inj hi]; exact hs)
  let e : ↥J ≃ Fin J.card := Fintype.equivFinOfCardEq (Fintype.card_coe J)
  let y (i : I) := if h : i ∈ J then point p (x (e ⟨i,h⟩)) else 0
  refine ⟨y,?_⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨u,z⟩ hz
  let v (i : Fin J.card) := motion p (x i) (z (e.symm i)).1 (z (e.symm i)).2
  have eq : assemble (reduced p) x v = family (chart p S) J y z := by
    rw [assemble_apply,← Equiv.sum_comp e]
    change _ = ∑ i : J, tang (chart p S) (y i) (z i)
    refine sum_congr rfl ?_
    intro i _
    have hy : y i = point p (x (e i)) := by simp [y,i.property]
    simp only [v,Equiv.symm_apply_apply,motion_apply p (hx _),hy,tang,
      LinearMap.coe_mk,AddHom.coe_mk]
  change B u + family (chart p S) J y z = 0 at hz
  rw [← eq] at hz
  have hu : B u ∈ B.range ⊓ (assemble (reduced p) x).range := by
    refine ⟨LinearMap.mem_range_self _ _,?_⟩
    rw [eq_neg_of_add_eq_zero_left hz]
    exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _)
  rw [he] at hu
  change B u = 0 at hu
  rw [hu,zero_add] at hz
  have hv : v = 0 := hf (hz.trans (map_zero _).symm)
  refine Prod.ext (hi (hu.trans (map_zero B).symm)) (funext fun i => ?_)
  have hk := motion_kernel p (hx (e i)) (z (e.symm (e i))).1 (z (e.symm (e i))).2
    (congrFun hv (e i))
  rw [Equiv.symm_apply_apply] at hk
  exact Prod.ext hk.1 hk.2

end Growth
end RankCompetition.TR05.Group
