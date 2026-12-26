import RankCompetition.TR05.Model
import RankCompetition.Semi

/-! Semialgebraicity without quantifying over chosen local inverses.
The projection theorem is the one used to construct the intrinsic
strategies in Chapter 7 of the monograph. -/

set_option autoImplicit false
noncomputable section

open StructureCompetition StructureCompetition.RealProjection
  StructureCompetition.SemiGeometry NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

abbrev Directions (n : Fin d → ℕ) := ∀ j : Fin d, Fin (n j) → ℝ

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem poly_dir {u : E → Directions n} (hu : PMap u) (i : Fin d) (k : Fin (n i)) :
    IsPoly (fun x => u x i k) :=
  hu (show Directions n →ₗ[ℝ] ℝ from
    {toFun := fun y => y i k, map_add' := by intros; rfl, map_smul' := by intros; rfl})

theorem poly_outer {u : E → Directions n} (hu : PMap u) (ix : Entry n) :
    IsPoly (fun x => Outer (u x) ix) := by
  change IsPoly (fun x => ∏ j, u x j (ix j))
  exact poly_prod _ (z:=fun j x => u x j (ix j)) fun j _ => poly_dir hu _ _

theorem poly_var {u v : E → Directions n} (hu : PMap u) (hv : PMap v) (ix : Entry n) :
    IsPoly (fun x => OuterVariation (u x) (v x) ix) := by
  let b (j k : Fin d) (x : E) := if k=j then v x k (ix k) else u x k (ix k)
  change IsPoly (fun x => ∑ j, ∏ k, b j k x)
  refine IsPoly.sum _ (z:=fun j x => ∏ k, b j k x) fun j _ =>
    poly_prod _ (z:=b j) fun k _ => ?_
  by_cases h : k=j
  · simp only [b,h,ite_true]
    exact poly_dir hv _ _
  · simp only [b,h,ite_false]
    exact poly_dir hu _ _

theorem poly_entry {a : E → Tensor n ℝ} (ha : PMap a) (ix : Entry n) :
    IsPoly (fun x => a x ix) :=
  ha (PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Entry n => ℝ) ix).toLinearMap

theorem semi_tensor_eq {a b : E → Tensor n ℝ}
    (ha : ∀ ix, IsPoly (fun x => a x ix)) (hb : ∀ ix, IsPoly (fun x => b x ix)) :
    Semi (fun x => a x = b x) := by
  refine (Semi.all_finite (p:=fun ix x => a x ix = b x ix)
    (fun ix => (ha ix).eq (hb ix))).congr ?_
  intro x
  exact ⟨fun h => by ext i; exact h i,fun h i => by rw [h]⟩

theorem semi_nonzero {a : E → Tensor n ℝ} (ha : PMap a) :
    Semi (fun x => a x ≠ 0) :=
  (semi_tensor_eq (a:=a) (b:=fun _ => 0) (poly_entry ha) (fun _ => IsPoly.const 0)).neg

theorem semi_tangent {a v : E → Tensor n ℝ} (ha : PMap a) (hv : PMap v) :
    Semi (fun x => RankOneTangent (a x) (v x)) := by
  let W := (E × Directions n) × Directions n
  have hf : PMap (fun z : W => z.1.2) := PMap.snd.comp PMap.fst
  have hg : PMap (fun z : W => z.2) := PMap.snd
  have h₁ := semi_tensor_eq (a := fun z : W => a z.1.1) (b := fun z => Outer z.1.2)
    (poly_entry (ha.comp (PMap.fst.comp PMap.fst))) (poly_outer hf)
  have h₂ := semi_tensor_eq (a := fun z : W => v z.1.1) (b := fun z => OuterVariation z.1.2 z.2)
    (poly_entry (hv.comp (PMap.fst.comp PMap.fst))) (poly_var hf hg)
  exact (h₁.and h₂).exists_vector.exists_vector

theorem semi_rankOne {a : E → Tensor n ℝ} (ha : PMap a) : Semi (fun x => RankOne (a x)) := by
  have he := semi_tensor_eq (a:=fun z : E × Directions n => a z.1) (b:=fun z => Outer z.2)
    (poly_entry (ha.comp PMap.fst)) (poly_outer PMap.snd)
  exact (semi_nonzero ha).and he.exists_vector

end RankCompetition.TR05
