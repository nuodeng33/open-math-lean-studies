module

public import RankCompetition.NR01.ShadowFacing

/-!
# Visible vertices and the simplicity criterion
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable {V T : Submodule ℝ (Fin r → ℝ)} [NeZero n] {p : Pair n r} {i : Fin n}


def Selected (p : Pair n r) (V : Submodule ℝ (Fin r → ℝ))
    (e : Fin n ↪ Points (normal p V) p.base) : Prop :=
  ∀ i, p.image (e i).val = column i

theorem column_inj (hn : 3 ≤ n) : Function.Injective (@column n) := by
  intro i j he
  exact root_inj n (by rw [← point_column hn i,← point_column hn j,he])

theorem Side.image_of_project (h : Side p V) (hn : 3 ≤ n)
    {x : Fin r → ℝ} (hx : Feasible (normal p V) p.base x)
    (he : p.project x = root i) : p.image x = column i := by
  obtain ⟨hm,hh,_⟩ := (h.feasible hn _).mp hx
  change mass n (p.image x) = 1 at hh
  change point n (p.image x) = root i at he
  funext j
  rw [coordinates hn (show p.image x ∈ hull n from h.hi hm),coordinates hn (column_mem _),
    hh,he,point_column hn,mass_column hn]

theorem Side.selected (h : Side p V) (hn : 3 ≤ n) :
    ∃ e : Fin n ↪ Points (normal p V) p.base, Selected p V e := by
  choose f hf using fun i => vertex_above (h.columns hn i)
  have he (i : Fin n) : p.image (f i).val = column i := by
    apply h.image_of_project hn (f i).property.1
    apply h.exposed hn i (f i).property.1
    exact weight_face ((side_small p.flip).exposing_feasible (p := p) hn i).2 (p.h_nn i)
      (exposing_zero p hn i) (hf i)
  exact ⟨⟨f,fun i j e => column_inj hn (by rw [← he i,← he j,e])⟩,he⟩

/-- The simplicity criterion only needs the indicated corner and its
opposite edge to be free from unselected vertices. -/
theorem Facing.corner (h : Facing p V T) (hn : 3 ≤ n)
    (hc : ∀ v : Points (normal p V) p.base,
      p.image v.val = column i → v.val = p.H i)
    (ht : TwoEnds p.flip T i) :
    Vertex (normal p V) p.base (p.H i) ∧ BasisSet (normal p V) (active (p.H i)) := by
  have hf := h.right.exposing_feasible (p := p) hn i
  have hz := exposing_zero p hn i
  apply (h.uniqueWeight hn ht hf hz).basis (h.left.lo p.base_mem) p.base_pos
    (p.base_mass hn) (h.left.no_ray hn) hf.2 (h.left.columns hn i) hz
  intro v hv
  exact hc v (h.left.image_of_project hn v.property.1 (h.left.exposed hn i v.property.1 hv))

variable {e : Fin n ↪ Points (normal p V) p.base}

theorem Selected.corner (h : Selected p V e) (hs : Side p V) (hn : 3 ≤ n)
    (hc : ∀ v : Points (normal p V) p.base,
      p.image v.val = column i → v ∈ Set.range e)
    (v : Points (normal p V) p.base) (hv : p.image v.val = column i) :
    v.val = p.H i := by
  have same (z : Points (normal p V) p.base) (hz : p.image z.val = column i) : z = e i := by
    obtain ⟨j,rfl⟩ := hc z hz
    exact congrArg e (column_inj hn ((h j).symm.trans hz))
  have uni (z : Points (normal p V) p.base) (hz : active (p.H i) ⊆ active z.val) : z = v := by
    have he := weight_face ((side_small p.flip).exposing_feasible (p := p) hn i).2
      (p.h_nn i) (exposing_zero p hn i) hz
    have hz' := hs.image_of_project hn z.property.1 (hs.exposed hn i z.property.1 he)
    exact (same z hz').trans (same v hv).symm
  obtain ⟨z,hz⟩ := vertex_above (hs.columns hn i)
  rw [uni z hz] at hz
  exact (vertex_of_unique (hs.no_ray hn) (hs.columns hn i) v hz uni).symm

theorem Selected.twoEnds (h : Selected p V e) (hs : Side p V) (hn : 3 ≤ n)
    (hc : ∀ v : Points (normal p V) p.base, p.image v.val i = 0 → v ∈ Set.range e) :
    TwoEnds p V i := by
  have hm (j : Fin n) := ((hs.feasible hn _).mp (e j).property.1).2.1
  refine ⟨(e i.rev).val,(e (i.rev+1)).val,?_,hm _,hm _,?_⟩
  · rw [h,h]
    exact fun eq => (cyclic_step hn i.rev).1 (column_inj hn eq)
  intro z hz
  obtain ⟨j,rfl⟩ := hc z hz
  rw [h,column,Gon.symm,← column] at hz
  exact ((column_zeros hn _ _).mp hz).imp (congrArg fun j => (e j).val)
    (congrArg fun j => (e j).val)
end RankCompetition.NR01.Odd.Cubic
