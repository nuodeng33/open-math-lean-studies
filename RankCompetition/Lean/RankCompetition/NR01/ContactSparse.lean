module

public import RankCompetition.NR01.ContactSupport
public import RankCompetition.NR01.TransferScaleSubset

/-! The same pressure and support restrictions hold in an orientation
where both families have been made sparse by choosing lift vertices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real Module
open scoped Classical

namespace RankCompetition.NR01.ContactTrace

open RankCompetition.NR01.Odd Odd.Cubic Odd.Slice Odd.Gon Transfer.Incidence

variable {n r : ℕ} [NeZero n]

theorem vertex_support {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}
    (x : Points W b) :
    (active x.val)ᶜ.card + finrank ℝ W ≤ r := by
  have h := LinearMap.finrank_le_finrank_of_injective x.property.2.inj
  rw [finrank_pi,Fintype.card_coe] at h
  have hi := card_le_univ (active x.val)
  rw [Fintype.card_fin] at hi
  rw [card_compl,Fintype.card_fin]
  omega

theorem row_live (p : Pair n 10) (hn : 33 ≤ n) {Y : Fin n → Fin 10 → ℝ}
    (hy : ∀ i k, 0 ≤ Y i k)
    (he : ∀ i j, ∑ k, p.H i k * Y j k = G i j) (k : Fin 10) : ∃ i, 0 < Y i k := by
  have hp := room_bound (by omega : 3 ≤ n) p.h_nn hy one_pos
    (fun i j => (he i j).trans (one_mul _).symm) {k}
  rw [card_compl,card_singleton,Fintype.card_fin] at hp
  have hm : (missing Y {k}).card ≤ 30 :=
    hp.trans ((room_small (by decide) (by decide)).trans (by decide))
  by_contra! ht
  have hz : missing Y {k} = univ := by
    ext i
    simp [missing,le_antisymm (ht i) (hy i k)]
  rw [hz,card_univ,Fintype.card_fin] at hm
  omega

theorem sparse_rows (p : Pair n 10) (hn : 33 ≤ n) :
    ∃ q : Pair n 10, finrank ℝ q.dir = finrank ℝ p.dir ∧
      ∀ i, (active (rows q i))ᶜ.card + 1 ≤ finrank ℝ q.dir := by
  have h₃ : 3 ≤ n := by omega
  obtain ⟨f,hf⟩ := (side_big p.flip).selected h₃
  let Y (i : Fin n) := (f i).val
  have hy (i : Fin n) (k : Fin 10) : 0 ≤ Y i k := (f i).property.1.2 k
  have he (i j : Fin n) : ∑ k, p.H i k * Y j k = G i j := by
    have ht := congrFun (hf j) i
    rw [p.flip.image_apply] at ht
    exact ht
  have he' (j i : Fin n) : ∑ k, Y j k * p.H i k = G j i := by
    rw [Gon.symm,← he]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  let q : Pair n 10 := ⟨Y,p.H,hy,p.h_nn,row_live p hn hy he,p.h_pos,he'⟩
  have hm := p.mass_dim h₃
  have hq := q.mass_dim h₃
  have hi : q.space = p.space := rfl
  rw [hi] at hq
  refine ⟨q,by omega,?_⟩
  intro i
  have hl := vertex_support (f i.rev)
  change (active (rows q i))ᶜ.card + finrank ℝ p.flip.bigDir ≤ 10 at hl
  have hd := p.flip.enlarged_dim h₃
  rw [Pair.flip_flip] at hd
  have hb := p.flip.big_dim h₃
  omega

theorem dim_floor (p : Pair n 10) (hn : 33 ≤ n) : 4 ≤ finrank ℝ p.dir := by
  have h₃ : 3 ≤ n := by omega
  obtain ⟨c,hg,hp,ht⟩ := exists_generic p.dir p.base p.base_pos
  obtain ⟨e,_⟩ := ht.embedding hg hp
  have hv := (p.count_le h₃).trans (Fintype.card_le_of_embedding e)
  by_contra! hl
  by_cases he : finrank ℝ p.dir = 0
  · have hh := hg.elementary_bound
    rw [he,Nat.choose_zero_right] at hh
    omega
  obtain ⟨j,hj,hh⟩ := hg.counts (p.no_ray h₃) rfl
  have hm (d u : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 3) (hu : u ≤ d) :
      1 ≤ contribution d 1 u := by interval_cases d <;> interval_cases u <;> decide
  have hu : ∑ _x : Points p.dir c, 1 ≤ ∑ x, contribution (finrank ℝ p.dir) 1 (j x) :=
    sum_le_sum fun x _ => hm _ _ (by omega) (by omega) (hj x)
  rw [sum_const,card_univ,smul_eq_mul,← hh 1 (by omega)] at hu
  have h := num_le p.dir c 1
  rw [Fintype.card_fin,Nat.choose_one_right] at h
  omega

def form (F : Data n 10) (u v bound : ℕ) :=
  (∀ i, (active (F.U i))ᶜ.card ≤ u) ∧
  (∀ j, (active (F.V j))ᶜ.card ≤ v) ∧
  (requests F.U).card + 3*n ≤ bound ∧
  4*n ≤ bound + (univ.filter (passes F)).card

theorem form_of_bound (F : Data n 10) {u v m : ℕ} (hn : 7 ≤ n)
    (hu : ∀ i, (active (F.U i))ᶜ.card ≤ u)
    (hv : ∀ j, (active (F.V j))ᶜ.card ≤ v)
    (hb : (requests F.U).card + 3*n ≤ m) : form F u v m := by
  have he : ((requests F.U).image (fun a => go a.1 a.2)).card ≤
      (requests F.U).card := card_image_le
  have hq : (quiet F.U).card ≤ (univ.filter (passes F)).card :=
    card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,quiet_passes F hn hi⟩)
  rw [quiet,card_compl,Fintype.card_fin] at hq
  exact ⟨hu,hv,hb,by omega⟩

/-- Both sparse bounds and the restriction on the number of failing rows
apply to the very same factorization. -/
theorem sparse_alternative (hn : 33 ≤ n) (h : Factors (slack n) 10) :
    ∃ F : Data n 10, form F 3 6 105 ∨ form F 4 5 126 := by
  have h₃ : 3 ≤ n := by omega
  obtain ⟨p⟩ := Pair.of_factors h₃ h
  obtain ⟨q,hq⟩ := p.smaller h₃
  obtain ⟨z,hz,hu⟩ := sparse_rows q hn
  obtain ⟨f,hf⟩ := (side_small z).selected h₃
  let F : Data n 10 := ⟨h₃,rows z,fun j => (f j).val,row_nonnegative z,
    fun j => (f j).property.1.2,fun i j => (congrFun (on_mark hf j) i).symm⟩
  have hv (j : Fin n) : (active (F.V j))ᶜ.card + finrank ℝ z.dir ≤ 10 :=
    vertex_support (f j)
  have hr (i : Fin n) : (active (F.U i))ᶜ.card + 1 ≤ finrank ℝ z.dir := hu i
  have hl := dim_floor z hn
  refine ⟨F,?_⟩
  by_cases he : finrank ℝ z.dir ≤ 4
  · left
    exact form_of_bound F (by omega) (fun i => by have := hr i;omega)
      (fun j => by have := hv j;omega) (request_four z hn he)
  right
  exact form_of_bound F (by omega) (fun i => by have := hr i;omega)
    (fun j => by have := hv j;omega) (request_ten z hn (by omega))

end RankCompetition.NR01.ContactTrace
