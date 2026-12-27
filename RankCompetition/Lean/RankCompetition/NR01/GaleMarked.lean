module

public import RankCompetition.NR01.GaleLimit
public import RankCompetition.NR01.GaleTarget

/-!
Each limiting nonzero ray can be normalized to recover the exact slack column. Independent choices on opposite sides still pair to the original matrix.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

variable {n : ℕ} [NeZero n] (p : Pair n 9) {j k : Fin n} {S T : Finset (Fin 9)}

def Labeled (j : Fin n) (S : Finset (Fin 9)) :=
  ∃ x ∈ p.space, (∀ i, 0 ≤ x i) ∧ support x ⊆ S ∧ p.image x = Gon.column j

theorem H_nonzero (hn : 3 ≤ n) (j : Fin n) : p.H j ≠ 0 := by
  intro he
  have h := p.mass_H hn j
  rw [he,map_zero] at h
  exact zero_ne_one h

theorem marker_weight (hn : 3 ≤ n) (j : Fin n) :
    0 < weight p.flip.base (p.H j) :=
  dot_pos p.flip.base_pos (p.h_nn j) (H_nonzero p hn j)

theorem from_shadow (hn : 3 ≤ n) (h : Shadowed p.space (activeCost p j) S) :
    Labeled p j S := by
  obtain ⟨x,hx,hn',hp,hs,ht⟩ := h
  have he := ray_eq p j hn hx hp ht
  have hm : 0 < p.mass x := by
    by_contra! hle
    have hg : ∀ i, 0 ≤ Gon.column j i := fun i => by
      rw [← p.image_H j]
      exact p.image_nn (p.h_nn _) _
    refine hn' (p.nonnegative_kernel hp (funext fun i => ?_))
    have hl := p.image_nn hp i
    rw [he,Pi.smul_apply,smul_eq_mul] at hl ⊢
    exact le_antisymm (mul_nonpos_of_nonpos_of_nonneg hle (hg i)) hl
  refine ⟨(p.mass x)⁻¹ • x,p.space.smul_mem _ hx,
    (fun i => mul_nonneg (inv_pos.mpr hm).le (hp i)),?_,?_⟩
  · intro i hi
    rw [mem_support,Pi.smul_apply,smul_eq_mul] at hi
    exact hs (mem_support.mpr (mul_ne_zero_iff.mp hi).2)
  rw [map_smul,he,inv_smul_smul₀ hm.ne']

omit [NeZero n] in
theorem opposite_annihilation {x : E} (hx : p.image x = 0) (hu : u ∈ p.flip.space) :
    weight u x = 0 := by
  rw [dot_swap]
  change u ∈ Submodule.span ℝ (Set.range p.U) at hu
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [dot_swap]
    exact congrFun hx i
  | zero => rw [map_zero]
  | add a b _ _ ia ib => rw [map_add,ia,ib,add_zero]
  | smul a b _ ih => rw [map_smul,ih,smul_zero]

omit [NeZero n] in
theorem mark_product (he : p.image x = Gon.column j)
    (hy : y ∈ p.flip.space) (he' : p.flip.image y = Gon.column k) :
    weight x y = Gon.G j k := by
  have h := opposite_annihilation p (x:=x-p.H j)
    (by rw [map_sub,he,p.image_H,sub_self]) hy
  rw [map_sub,sub_eq_zero] at h
  rw [dot_swap,h,dot_swap]
  exact congrFun he' j

omit [NeZero n] in
theorem labeled_zero (hj : Labeled p j S) (hk : Labeled p.flip k T)
    (hd : Disjoint S T) : Gon.G j k = 0 := by
  obtain ⟨x,hx,hp,hs,he⟩ := hj
  obtain ⟨y,hy,hq,ht,hf⟩ := hk
  rw [← mark_product p he hy hf,weight_zero_iff hp hq]
  exact hd.mono hs ht

end RankCompetition.NR01.Gale.Flag
