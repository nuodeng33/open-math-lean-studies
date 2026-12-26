module

public import RankCompetition.NR01.SubsetCircle
public import RankCompetition.NR01.SubsetLift
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
For each selected vertex we need one vertex in the first lift.
In the other lift the two incident rows give a face containing at
least two vertices. Each vertex of the other lift can be used by
at most two selected columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Module Finset
open scoped Classical
namespace RankCompetition.NR01.Restriction
open RankCompetition.NR01.Odd
open Slice Family
open scoped Matrix

variable {n r : ℕ} {J K : Type*} [Fintype J] [Fintype K]

structure Representation (u : J → Fin n) (K : Type*) [Fintype K] where
  U : Family (Fin n) K
  H : Family J K
  prod : ∀ i j, ∑ k, U.a i k * H.a j k = Gon.G i (u j)

def restricted (u : J → Fin n) (i : Fin n) (j : J) := slack n i (u j)

theorem trim (u : J → Fin n) (h : Factors (restricted u) r) :
    ∃ s : Finset (Fin r), Nonempty (Representation u s) := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  let s := univ.filter fun k => (∃ i : Fin n, 0 < a i.rev k) ∧ ∃ j, 0 < b k j
  refine ⟨s,⟨⟨⟨fun i k => a i.rev k, fun _ _ => ha _ _,
    fun k => (mem_filter.mp k.property).2.1⟩, ⟨fun j k => b k j,fun j k => hb k j,
    fun k => (mem_filter.mp k.property).2.2⟩,?_⟩⟩⟩
  intro i j
  change (∑ k : s, a i.rev k * b k j) = Gon.G i (u j)
  rw [← Gon.rev_entry,← show restricted u i.rev j = slack n i.rev (u j) from rfl,he]
  rw [← sum_subtype s (fun _ => Iff.rfl) (fun k => a i.rev k * b k j)]
  apply sum_subset (subset_univ _)
  intro k _ hk
  by_contra hne
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hne
  exact hk (mem_filter.mpr ⟨mem_univ _,⟨i,(ha _ _).lt_of_ne hx.symm⟩,
    ⟨j,(hb _ _).lt_of_ne hy.symm⟩⟩)

namespace Representation

variable {u : J → Fin n} (p : Representation u K)

omit [Fintype J] in
theorem image_H (j : J) : p.U.image (p.H.a j) = Gon.G (u j) :=
  funext fun i => (p.prod i j).trans (Gon.symm i (u j))

omit [Fintype J] in
theorem image_U (i : Fin n) : p.H.image (p.U.a i) = (Gon.G i) ∘ u := by
  ext j
  rw [image_apply,Function.comp_apply,← p.prod]
  exact sum_congr rfl fun k _ => mul_comm ..

theorem balanced :
    finrank ℝ p.U.space + finrank ℝ p.H.space ≤ Fintype.card K + 3 := by
  let A := Matrix.of p.U.a
  let B := (Matrix.of p.H.a)ᵀ
  have he : A * B = (Matrix.of (@Gon.G n)).submatrix id u := by
    ext i j
    exact p.prod i j
  have h := Matrix.rank_mul_ge A B
  rw [he] at h
  have hA : A.rank = finrank ℝ p.U.space := by
    rw [← Matrix.rank_transpose]
    rfl
  have hB : B.rank = finrank ℝ p.H.space := rfl
  rw [hA,hB] at h
  have hb := ((Matrix.of (@Gon.G n)).rank_submatrix_le id u).trans (Gon.rank_bound n)
  omega

include p in
omit [Fintype J] in
theorem available (hn : 3 ≤ n) [Nonempty J] : Nonempty K := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨i,hi⟩ := G_positive hn (u j)
  rw [← p.prod] at hi
  by_contra! he
  simp at hi

omit [Fintype J] in
theorem H_ne (hn : 3 ≤ n) (j : J) : p.H.a j ≠ 0 := by
  obtain ⟨i,hi⟩ := G_positive hn (u j)
  intro e
  rw [← p.prod,e] at hi
  simp at hi

theorem U_ne (hu : Function.Injective u) (hs : 3 ≤ Fintype.card J)
    (hn : 3 ≤ n) (i : Fin n) : p.U.a i ≠ 0 := by
  intro e
  have hh : Gon.G i ∘ u = 0 := by rw [← p.image_U,e,map_zero]
  obtain ⟨l,h⟩ := G_positive hn i
  have hnz : Gon.G i ≠ 0 := fun e' => h.ne' ((Gon.symm l i).trans (congrFun e' l))
  have hc := (circular_row i).few Function.injective_id hnz
  have hle : (univ.image u) ⊆ univ.filter (fun j => Gon.G i j = 0) := by
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,congrFun hh k⟩
  rw [← card_univ,← card_image_of_injective _ hu] at hs
  exact (Nat.not_succ_le_self 2) (hs.trans ((card_le_card hle).trans hc))

theorem U_distinct (hu : Function.Injective u) (hs : 3 ≤ Fintype.card J)
    (hn : 3 ≤ n) {i l : Fin n} (hne : i ≠ l) :
    unit (p.U.a i) ≠ unit (p.U.a l) := by
  intro he
  let t (k : Fin n) := (total K (p.U.a k))⁻¹
  have ht : 0 < t i := inv_pos.mpr (total_pos (p.U.nn i) (p.U_ne hu hs hn i))
  have hc := ((circular_row i).smul (t i)).add ((circular_row l).smul (-t l))
  have hv := congrArg p.H.image he
  rw [unit,unit,map_smul,map_smul,image_U,image_U] at hv
  have h₃ : 3 ≤ (univ.image u).card := by rw [card_image_of_injective _ hu,card_univ]; exact hs
  have hz := hc.unique Function.injective_id (univ.image u) h₃ (by
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    change t i * Gon.G i (u k) + (-t l) * Gon.G l (u k) = 0
    rw [neg_mul,← sub_eq_add_neg]
    exact sub_eq_zero.mpr (congrFun hv k))
  obtain ⟨k,hk,hz'⟩ := G_separate hn hne
  have h := congrFun hz k
  change t i * Gon.G i k + (-t l) * Gon.G l k = 0 at h
  rw [Gon.symm i k,Gon.symm l k,hz',mul_zero,add_zero] at h
  exact (mul_pos ht hk).ne' h

variable [Nonempty K]

omit [Nonempty K] in
private theorem eval_circular {L M : Type*} {v : M → Fin n}
    (a : Family L K) (b : Family M K) {z : K → ℝ}
    (h : ∀ l, Circular v (b.image (a.a l))) (hz : z ∈ a.space) :
    Circular v (b.image z) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    exact h l
  | zero => rw [map_zero]; exact Circular.zero _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul t x _ hx => rw [map_smul]; exact hx.smul t

theorem count_H (hu : Function.Injective u) (hn : 3 ≤ n) :
    Fintype.card J ≤ Fintype.card (Points p.H.dir p.H.base) := by
  choose f hf using fun j => p.H.support p.U j (p.H_ne hn j)
  apply Fintype.card_le_of_injective f
  intro i j e
  by_contra hne
  let z := p.U.image (f i).val
  have h : Circular id z := eval_circular p.H p.U
    (fun l => by rw [p.image_H]; exact circular_row _)
    (((p.H.normalized _).mp (f i).property.1.1).1)
  have he : z = p.U.image (f j).val := congrArg (fun x => p.U.image x.val) e
  obtain ⟨l,k,hlk,hl,hk⟩ := G_zeros hn (u i)
  obtain ⟨m,hm,hm'⟩ := G_separate hn (hu.ne hne)
  have hlm : l ≠ m := fun t => hm.ne' (by rw [← t,hl])
  have hkm : k ≠ m := fun t => hm.ne' (by rw [← t,hk])
  have h₁ (a) (ha : Gon.G a (u i) = 0) : z a = 0 := hf i a ((p.prod a i).trans ha)
  have h₂ : z m = 0 := by rw [he]; exact hf j m ((p.prod m j).trans hm')
  have h₃ : 2 < (univ.filter fun a => z a = 0).card := two_lt_card_iff.mpr
    ⟨l,k,m,mem_filter.mpr ⟨mem_univ _,h₁ l hl⟩,mem_filter.mpr ⟨mem_univ _,h₁ k hk⟩,
     mem_filter.mpr ⟨mem_univ _,h₂⟩,hlk,hlm,hkm⟩
  exact h₃.not_ge (h.few Function.injective_id (p.H.nonzero p.U (f i)))

theorem count_U_pair (hu : Function.Injective u) (hs : 3 ≤ Fintype.card J)
    (hn : 3 ≤ n) (j : J) :
    2 ≤ (univ.filter fun x : Points p.U.dir p.U.base => p.H.image x.val j = 0).card := by
  obtain ⟨i,l,hil,hi,hl⟩ := G_zeros hn (u j)
  let a (i : Fin n) := unit (p.U.a i)
  have ha (i : Fin n) := p.U.feasible i (p.U_ne hu hs hn i)
  have he (i : Fin n) (h : Gon.G i (u j) = 0) : p.H.image (a i) j = 0 := by
    simp [a,unit,map_smul,p.image_U,h]
  obtain ⟨v,hv⟩ := vertex_above (ha i)
  have hz : p.H.image v.val j = 0 := p.H.vanish (ha i).2 hv (he i hi)
  obtain ⟨y,hy,hz',hne⟩ : ∃ y, Feasible p.U.dir p.U.base y ∧
      p.H.image y j = 0 ∧ y ≠ v.val := by
    by_cases hit : a i = v.val
    · refine ⟨a l, ha l, he l hl, fun h => p.U_distinct hu hs hn hil (hit.trans h.symm)⟩
    · exact ⟨a i,ha i,he i hi,hit⟩
  obtain ⟨w,hw,hsub⟩ := Family.second p.U.no_ray v hy hne
  have hwz : p.H.image w.val j = 0 := by
    have ht : active (v.val + y) ⊆ active w.val := by
      intro k hk
      have hsum := mem_active.mp hk
      change v.val k + y k = 0 at hsum
      obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (v.property.1.2 k) (hy.2 k)).mp hsum
      exact hsub (mem_inter.mpr ⟨mem_active.mpr h₁,mem_active.mpr h₂⟩)
    exact p.H.vanish (x:=v.val + y) (j:=j) (fun k => add_nonneg (v.property.1.2 k) (hy.2 k)) ht
      (by simp [map_add,hz,hz'])
  exact one_lt_card_iff.mpr ⟨w,v,mem_filter.mpr ⟨mem_univ _,hwz⟩,
    mem_filter.mpr ⟨mem_univ _,hz⟩,hw⟩

theorem count_U (hu : Function.Injective u) (hs : 3 ≤ Fintype.card J)
    (hn : 3 ≤ n) :
    Fintype.card J ≤ Fintype.card (Points p.U.dir p.U.base) := by
  let R (j : J) (x : Points p.U.dir p.U.base) := p.H.image x.val j = 0
  have ht (x : Points p.U.dir p.U.base) : (univ.filter fun j => R j x).card ≤ 2 := by
    have he : Circular u (p.H.image x.val) := eval_circular p.U p.H (v:=u)
      (fun i => by rw [p.image_U]; exact (circular_row i).reindex u)
      (((p.U.normalized _).mp x.property.1.1).1)
    exact he.few hu (p.U.nonzero p.H x)
  have h : ∑ _ : J, 2 ≤ ∑ _ : Points p.U.dir p.U.base, 2 :=
    (sum_le_sum (s:=univ) (fun j _ => p.count_U_pair hu hs hn j)).trans
      ((sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s:=univ) (t:=univ)).le.trans
        (sum_le_sum fun x _ => ht x))
  rw [sum_const,sum_const,card_univ,card_univ,smul_eq_mul,smul_eq_mul] at h
  omega

end Representation
end RankCompetition.NR01.Restriction
