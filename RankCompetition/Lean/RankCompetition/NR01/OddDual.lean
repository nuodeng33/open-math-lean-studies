module

public import RankCompetition.NR01.OddFactors

/-!
# Rank balance, simultaneous lifts and the opposite vertex bound

At equality in rank balance, a normalization supported on few coordinates
of one slice gives a point with many active coordinates on the opposite
slice. This argument uses both sides of the same factorization.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Module Finset
namespace RankCompetition.NR01.Odd

theorem dim_map {V V' : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup V'] [Module ℝ V']
    (X : Submodule ℝ V) (f : V →ₗ[ℝ] V') :
    finrank ℝ (X.map f) + finrank ℝ (X ⊓ f.ker : Submodule ℝ V) = finrank ℝ X := by
  let g := f.comp X.subtype
  have h : g.ker.map X.subtype = X ⊓ f.ker := by
    ext z
    rw [Submodule.mem_map, Submodule.mem_inf]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · rintro ⟨hx,hf⟩
      exact ⟨⟨z,hx⟩,hf,rfl⟩
  rw [← h, Submodule.finrank_map_subtype_eq]
  have he := g.finrank_range_add_finrank_ker
  rw [show g = f.comp X.subtype from rfl, LinearMap.range_comp, X.range_subtype] at he
  exact he

namespace Pair

variable {n r : ℕ} (p : Pair n r)

theorem opposite_kernel (h : r + 3 ≤ finrank ℝ p.space + finrank ℝ p.flip.space) :
    p.image.ker ≤ p.space := by
  have he := dim_map p.space p.image
  rw [p.image_space] at he
  have hr : finrank ℝ (Gon.hull n) ≤ 3 := Gon.rank_bound n
  have hk := p.image.finrank_range_add_finrank_ker
  rw [p.image_rank, finrank_pi, Fintype.card_fin] at hk
  have eq : p.space ⊓ p.image.ker = p.image.ker :=
    Submodule.eq_of_le_of_finrank_le inf_le_right (by omega)
  exact inf_eq_right.mp eq

variable [NeZero n]

theorem mass_dim (h3 : 3 ≤ n) :
    finrank ℝ p.dir + 1 = finrank ℝ p.space := by
  have ht : p.space.map p.mass = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    exact Submodule.mem_map.mpr ⟨z • p.H 0, p.space.smul_mem _ (p.H_mem _),
      by simp [p.mass_H h3]⟩
  have h := dim_map p.space p.mass
  rw [ht] at h
  have he : finrank ℝ (⊤ : Submodule ℝ ℝ) = 1 := by simp
  rw [he, add_comm] at h
  exact h

theorem dimension_sum (h3 : 3 ≤ n) :
    finrank ℝ p.dir + finrank ℝ p.flip.dir ≤ r + 1 := by
  have h := p.row_rank_sum
  rw [← p.mass_dim h3, ← p.flip.mass_dim h3] at h
  omega

theorem project_rep (h3 : 3 ≤ n) {j : Fin n}
    {x : Fin r → ℝ} (hx : Slice.Feasible p.dir p.base x)
    (hs : Slice.active (p.H j) ⊆ Slice.active x) : p.project x = Gon.root j := by
  obtain ⟨hm,hh⟩ := (p.normalized h3 _).mp hx.1
  refine Gon.exposed h3 j (p.image_mem hm) hh ?_
  intro i hi
  have he : p.image (p.H j) i = 0 := by rw [p.image_H, hi]
  rw [image_apply]
  refine sum_eq_zero fun k _ => ?_
  rcases mul_eq_zero.mp (p.image_vanish (p.h_nn j) he k) with h | h
  · rw [h, zero_mul]
  · rw [Slice.mem_active.mp (hs (Slice.mem_active.mpr h)), mul_zero]

theorem representatives (h3 : 3 ≤ n) :
    ∃ e : Fin n ↪ Slice.Points p.dir p.base, ∀ j, p.project (e j).val = Gon.root j := by
  choose f hf using fun j => Slice.vertex_above (p.H_feasible h3 j)
  have he (j : Fin n) := p.project_rep h3 (f j).property.1 (hf j)
  refine ⟨⟨f, ?_⟩, he⟩
  intro i j e
  apply Gon.root_inj n
  rw [← he i, ← he j, e]

theorem count_le (h3 : 3 ≤ n) :
    n ≤ Fintype.card (Slice.Points p.dir p.base) := by
  obtain ⟨e,_⟩ := p.representatives h3
  simpa using Fintype.card_le_of_embedding e

theorem picture (h3 : 3 ≤ n)
    :
    ∃ M : Slice.Picture n p.dir p.base, M.space = p.space ∧ M.mass = p.mass := by
  obtain ⟨e,he⟩ := p.representatives h3
  classical
  refine ⟨{
    space := p.space
    mass := p.mass
    proj := p.project
    dir := p.dir_iff
    mem := fun x => ((p.normalized h3 _).mp x.property.1.1).1
    norm := fun x => ((p.normalized h3 _).mp x.property.1.1).2
    marks := univ.image e
    count := by rw [card_image_of_injective _ e.injective, card_univ, Fintype.card_fin]
    root := ?_
    inj := ?_
  }, rfl, rfl⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [he, Gon.is_root]
  · intro x hx y hy eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [he,he] at eq
    exact congrArg e (Gon.root_inj n eq)

private theorem one_mem (h3 : 3 ≤ n) :
    (fun _ : Fin n => (1:ℝ)) ∈ Gon.hull n := by
  let c := cos (theta n)
  let d := Gon.beta n
  have hw := (Gon.hull n).smul_mem (2 * c * (d + c))⁻¹
    ((Gon.hull n).add_mem
      ((Gon.hull n).smul_mem d ((Gon.hull n).add_mem
        (Gon.column_mem (0 : Fin n)) (Gon.column_mem (0 : Fin n).rev)))
      ((Gon.hull n).smul_mem c ((Gon.hull n).add_mem
        (Gon.column_mem (Gon.mid n)) (Gon.column_mem (Gon.mid n).rev))))
  convert hw using 1
  funext j
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Gon.column]
  rw [Gon.symm j 0, Gon.symm j (0 : Fin n).rev, Gon.symm j (Gon.mid n),
    Gon.symm j (Gon.mid n).rev, mul_comm, ← div_eq_mul_inv]
  exact (Gon.mass_column h3 j).symm

/-- A sparse normalization of one lift forces at least as many active
coordinates at a vertex of the opposite lift. -/
theorem opposite_vertex (h3 : 3 ≤ n)
    (heq : r + 3 ≤ finrank ℝ p.space + finrank ℝ p.flip.space)
    {u : Fin r → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hm : ∀ z ∈ p.space, Slice.weight u z = p.mass z) :
    ∃ x : Slice.Points p.flip.dir p.flip.base, Slice.active u ⊆ Slice.active x.val := by
  have hi : p.flip.image u = fun _ => 1 := by
    funext j
    rw [image_apply, ← p.mass_H h3 j, ← hm _ (p.H_mem j), Slice.weight_apply]
    exact sum_congr rfl fun k _ => mul_comm (p.H j k) (u k)
  have hmem : u ∈ p.flip.space := by
    have h : p.flip.image u ∈ p.flip.space.map p.flip.image := by
      rw [p.flip.image_space, hi]
      exact one_mem h3
    obtain ⟨z, hz, e⟩ := Submodule.mem_map.mp h
    have hk : u - z ∈ p.flip.image.ker := by
      rw [LinearMap.mem_ker, map_sub, e, sub_self]
    have he := p.flip.opposite_kernel (by rw [flip_flip, add_comm (finrank ℝ p.flip.space)]; exact heq)
    exact (p.flip.space.sub_mem_iff_left hz).mp (he hk)
  have hp : 0 < p.flip.mass u := by
    rw [mass, LinearMap.comp_apply, hi]
    change 0 < (Gon.beta n * (1 + 1) + cos (theta n) * (1 + 1)) /
      (2 * cos (theta n) * (Gon.beta n + cos (theta n)))
    have hc := Gon.cos_pos h3
    have hb := Gon.beta_pos h3
    positivity
  let y := (p.flip.mass u)⁻¹ • u
  have hy : Slice.Feasible p.flip.dir p.flip.base y := by
    refine ⟨(p.flip.normalized h3 _).mpr
      ⟨p.flip.space.smul_mem _ hmem, by simp [y, hp.ne']⟩, ?_⟩
    exact fun i => mul_nonneg (inv_nonneg.mpr hp.le) (hu i)
  obtain ⟨x,hx⟩ := Slice.vertex_above hy
  exact ⟨x, fun i h => hx (Slice.mem_active.mpr (by simp [y, Slice.mem_active.mp h]))⟩

end Pair
end RankCompetition.NR01.Odd
