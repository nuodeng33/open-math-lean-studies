module

public import RankCompetition.NR01.OddTen
public import RankCompetition.NR01.Support

/-!
# Necessary data at the two largest orders below the ten-factor bound

Any ten-term factorization at order 41 or 42 has a side with a simple
five-dimensional slice on exactly 42 vertices. All pairs of the ten
coordinates occur in active sets. At order 42 every vertex is projected
bijectively, and every actual factor column is one of those vertices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd

namespace Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

structure FullFive (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) : Prop where
  dim : finrank ℝ W = 5
  size : Fintype.card (Points W b) = 42
  simple : ∀ x : Points W b, BasisSet W (active x.val)
  cover : ∀ S : Finset I, S.card ≤ 2 → ∃ x : Points W b, S ⊆ active x.val

theorem full_five (hW : NoRay W) (hb : ∀ i, 0 < b i)
    (hr : Fintype.card I = 10) (hd : finrank ℝ W ≤ 5)
    (hsize : 41 ≤ Fintype.card (Points W b)) : FullFive W b := by
  obtain ⟨c,hc,hpos,hp⟩ := exists_generic W b hb
  obtain ⟨e,he⟩ := hp.embedding hc hpos
  have hv := hsize.trans (Fintype.card_le_of_embedding e)
  have hdim : finrank ℝ W = 5 := by
    by_contra ne
    have := hc.ten_low hW hr (by omega)
    omega
  obtain ⟨hmax,hpair⟩ := (hc.ten_count hW hr hdim).2 hv
  have hcov (S : Finset I) (hs : S.card ≤ 2) :
      ∃ x : Points W c, S ⊆ active x.val :=
    faces_cover (k := 2) (by rw [hr]; decide) (by rw [hr,hpair]; decide) hs
  have hs := hp.simple_if hc e he (fun S h => hcov S (by omega))
  refine ⟨hdim,(hp.same_size hc hpos hs).trans hmax,hs,?_⟩
  intro S hS
  obtain ⟨y,hy⟩ := hcov S hS
  obtain ⟨x,hx⟩ := hp.specialize hc y.property
  exact ⟨x,hy.trans hx⟩


theorem FullFive.card (hs : FullFive W b) (x : Points W b) :
    (active x.val).card = 5 := (hs.simple x).card.trans hs.dim

/-- Each common set of active inequalities supporting exactly two vertices
is their full edge if dropping any further active label produces a third. -/
theorem FullFive.edge (hs : FullFive W b) (hW : NoRay W)
    {x y : Points W b} (hne : x ≠ y) {S : Finset I}
    (hx : S ⊆ active x.val) (hy : S ⊆ active y.val)
    (hall : ∀ z : Points W b, S ⊆ active z.val → z = x ∨ z = y) :
    Linked x y ∧ S = active x.val ∩ active y.val ∧ S.card = 4 := by
  obtain ⟨D,hd⟩ := directions_of_basis hs.simple
  have pivot (i : I) (hi : i ∈ active x.val) (hn : i ∉ S) :
      i ∉ active y.val ∧ ∀ j ∈ active x.val, j ≠ i → j ∈ active y.val := by
    obtain ⟨w,_,_,_,hwi,hkeep,_⟩ := hd.pivot hW x hi
    have hw : S ⊆ active w.val :=
      fun j hj => hkeep j (hx hj) fun he => hn (he ▸ hj)
    rcases hall w hw with e|e
    · exact (hwi (e.symm ▸ hi)).elim
    · exact e ▸ And.intro hwi hkeep
  have hlink : Linked x y := by
    have he : ∃ i ∈ active x.val, i ∉ active y.val := by
      by_contra! h
      exact hne (Subtype.ext (x.property.unique y.property.1.1 fun j => h j))
    obtain ⟨i,hi,hne'⟩ := he
    exact ⟨i,hi,pivot i hi fun h => hne' (hy h)⟩
  have heq : S = active x.val ∩ active y.val := by
    refine Subset.antisymm (subset_inter hx hy) ?_
    intro i hi
    obtain ⟨hxi,hyi⟩ := mem_inter.mp hi
    by_contra h
    exact (pivot i hxi h).1 hyi
  refine ⟨hlink,heq,?_⟩
  have h := hlink.inter_card
  rw [← heq,hs.card] at h
  omega

/-- A point contained in only one vertex's active face is that vertex. -/
theorem vertex_of_unique (hW : NoRay W) {x : I → ℝ} (hx : Feasible W b x)
    (y : Points W b) (hy : active x ⊆ active y.val)
    (huni : ∀ z : Points W b, active x ⊆ active z.val → z = y) : x = y.val := by
  by_contra he
  let u := x-y.val
  have hu : u ∈ W := diff_mem hx.1 y.property.1.1
  have hn : ∃ j ∈ univ, u j < 0 := by
    by_contra! hh
    exact he (sub_eq_zero.mp (hW u hu fun j => hh j (mem_univ _)))
  have hdir : ∀ j ∈ univ, y.val j = 0 → 0 ≤ u j := by
    intro j _ hj
    simp [u,hj,hx.2 j]
  obtain ⟨t,_,hp,j,_,hj,_,hnew⟩ := step (fun i _ => y.property.1.2 i) hdir hn
  have hf : Feasible W b (y.val + t • u) := by
    refine ⟨?_,fun i => hp i (mem_univ i)⟩
    rw [add_sub_right_comm]
    exact W.add_mem y.property.1.1 (W.smul_mem t hu)
  obtain ⟨z,hz⟩ := vertex_above hf
  have he' : z = y := by
    apply huni z
    intro i hi
    apply hz
    simp [u,mem_active.mp hi,mem_active.mp (hy hi)]
  subst z
  exact hj.ne' (mem_active.mp (hz (mem_active.mpr hnew)))

end Slice

namespace Pair

variable {n : ℕ} [NeZero n] (p : Pair n 10)

include p in
theorem small_side_41 (h : 41 ≤ n) :
    ∃ q : Pair n 10, Slice.FullFive q.dir q.base := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨q,hq⟩ := p.smaller h3
  exact ⟨q,Slice.full_five (q.no_ray h3) q.base_pos (Fintype.card_fin 10)
    hq (h.trans (q.count_le h3))⟩

theorem all_vertices (p : Pair 42 10) (hs : Slice.FullFive p.dir p.base) :
    ∃ e : Fin 42 ≃ Slice.Points p.dir p.base, ∀ j, (e j).val = p.H j := by
  obtain ⟨f,hf⟩ := p.representatives (by decide)
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective,by rw [Fintype.card_fin,hs.size]⟩
  have hu (j : Fin 42) (z : Slice.Points p.dir p.base)
      (hz : Slice.active (p.H j) ⊆ Slice.active z.val) : z = f j := by
    obtain ⟨i,rfl⟩ := bij.2 z
    exact congrArg f (Gon.root_inj _ ((hf i).symm.trans
      (p.project_rep (by decide) (f i).property.1 hz)))
  refine ⟨Equiv.ofBijective f bij, fun j => ?_⟩
  obtain ⟨y,hy⟩ := Slice.vertex_above (p.H_feasible (by decide) j)
  have h := hu j y hy
  rw [h] at hy
  exact (Slice.vertex_of_unique (p.no_ray (by decide))
    (p.H_feasible (by decide) j) (f j) hy (hu j)).symm

def rowLabels (i : Fin n) : Finset (Fin 10) :=
  univ.filter fun k => p.U i.rev k ≠ 0

omit [NeZero n] in
theorem row_vanish (i j : Fin n) :
    p.rowLabels i ⊆ Slice.active (p.H j) ↔ slack n i j = 0 := by
  have he : p.image (p.H j) i.rev = slack n i j := by
    rw [image_H, Gon.column, ← Gon.rev_entry, Fin.rev_rev]
  rw [← he]
  constructor
  · intro h
    rw [image_apply]
    apply sum_eq_zero
    intro k _
    by_cases hk : p.U i.rev k = 0
    · exact mul_eq_zero_of_left hk _
    · exact mul_eq_zero_of_right _ (Slice.mem_active.mp
        (h (mem_filter.mpr ⟨mem_univ _,hk⟩)))
  · intro he' k hk
    exact Slice.mem_active.mpr ((mul_eq_zero.mp
      (p.image_vanish (p.h_nn j) he' k)).resolve_left (mem_filter.mp hk).2)

def succIndex (i : Fin n) : Fin n :=
  if h : i.val+1 < n then ⟨i.val+1,h⟩ else ⟨0,Nat.pos_of_ne_zero (NeZero.ne _)⟩

theorem succIndex_ne (h3 : 3 ≤ n) (i : Fin n) : succIndex i ≠ i := by
  unfold succIndex
  split <;> intro e <;> have := congrArg Fin.val e <;> simp only at this <;> omega

theorem incident_iff (i j : Fin n) :
    incident i j ↔ j = i ∨ j = succIndex i := by
  unfold incident succIndex
  split <;> simp only [Fin.ext_iff] <;> omega

theorem row_labels_42 (q : Pair 42 10) (hs : Slice.FullFive q.dir q.base) (i : Fin 42) :
    q.rowLabels i = Slice.active (q.H i) ∩ Slice.active (q.H (succIndex i)) ∧
      (q.rowLabels i).card = 4 := by
  obtain ⟨e,he⟩ := q.all_vertices hs
  have h (j : Fin 42) : q.rowLabels i ⊆ Slice.active (e j).val ↔
      j = i ∨ j = succIndex i := by
    rw [he, q.row_vanish, zero_iff (by decide), incident_iff]
  have hne : e i ≠ e (succIndex i) := fun e' =>
    succIndex_ne (by decide) i (e.injective e').symm
  have hpair : ∀ z : Slice.Points q.dir q.base,
      q.rowLabels i ⊆ Slice.active z.val → z = e i ∨ z = e (succIndex i) := by
    intro z hz
    obtain ⟨j,rfl⟩ := e.surjective z
    exact ((h j).mp hz).imp (congrArg e) (congrArg e)
  have result := (hs.edge (q.no_ray (by decide)) hne
    ((h i).mpr (Or.inl rfl)) ((h _).mpr (Or.inr rfl)) hpair).2
  rw [he,he] at result
  refine ⟨result.1.trans ?_, result.2⟩
  ext k
  simp only [Finset.mem_inter]

end Pair

theorem five_dimensional_necessary {n : ℕ} (hn : 41 ≤ n)
    (h : Factors (slack n) 10) :
    letI : NeZero n := ⟨by omega⟩
    ∃ p : Pair n 10, Slice.FullFive p.dir p.base := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨p⟩ := Pair.of_factors (by omega) h
  exact p.small_side_41 hn

/-- A concrete reduction to distinct five-sets and four-set row supports
with no assumptions on the input factorization. -/
theorem shadow_42 (h : Factors (slack 42) 10) :
    ∃ p : Pair 42 10, Slice.FullFive p.dir p.base ∧
      Function.Injective (fun i => Slice.active (p.H i)) ∧
      (∀ i, (Slice.active (p.H i)).card = 5) ∧
      (∀ i, p.rowLabels i = Slice.active (p.H i) ∩ Slice.active (p.H (Pair.succIndex i)) ∧
        (p.rowLabels i).card = 4) ∧
      (∀ S : Finset (Fin 10), S.card ≤ 2 → ∃ i, S ⊆ Slice.active (p.H i)) := by
  obtain ⟨p,hs⟩ := five_dimensional_necessary (by decide) h
  obtain ⟨e,he⟩ := p.all_vertices hs
  refine ⟨p,hs,?_,?_,p.row_labels_42 hs,?_⟩
  · intro i j eq
    apply e.injective
    apply Slice.active_injective p.dir p.base
    change Slice.active (e i).val = Slice.active (e j).val
    rw [he,he]
    exact eq
  · intro i
    rw [← he]
    exact hs.card _
  · intro S hS
    obtain ⟨x,hx⟩ := hs.cover S hS
    obtain ⟨i,rfl⟩ := e.surjective x
    exact ⟨i,by rw [← he]; exact hx⟩

end RankCompetition.NR01.Odd
