module

public import RankCompetition.NR01.ContactLift
public import RankCompetition.NR01.TransferTenCounts
public import RankCompetition.NR01.OddTen

/-! Any width-ten factorization from order thirty-three on gives an
orientation with few open ratios. Every singular vertex consumes at least
one additional vertex in a generic perturbation, so simplicity is not
assumed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real Module
open scoped Classical

namespace RankCompetition.NR01.ContactTrace

open RankCompetition.NR01.Odd Odd.Cubic Odd.Slice

variable {W : Submodule ℝ (Fin 10 → ℝ)} {b : Fin 10 → ℝ}

theorem all_singletons (hw : NoRay W) (hg : Generic W b) (hd : finrank ℝ W ≤ 5)
    (hn : 33 ≤ Fintype.card (Points W b)) :
    ∀ S : Finset (Fin 10), S.card ≤ 1 → ∃ x : Points W b, S ⊆ active x.val := by
  let H := univ.filter fun i : Fin 10 => ∃ x : Points W b, i ∈ active x.val
  have h₁ : H.card ≤ num W b 1 := by
    have hs : H.image (fun i => ({i} : Finset (Fin 10))) ⊆ faces W b 1 := by
      intro T ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
      exact mem_faces.mpr ⟨card_singleton _,x,singleton_subset_iff.mpr hx⟩
    have hi : Function.Injective (fun i => ({i}:Finset (Fin 10))) :=
      fun _ _ h => singleton_injective h
    exact (card_image_of_injective H hi).symm.le.trans (card_le_card hs)
  have h₂ : num W b 2 ≤ H.card.choose 2 := by
    have hs : faces W b 2 ⊆ H.powersetCard 2 := by
      intro T ht
      obtain ⟨hc,x,hx⟩ := mem_faces.mp ht
      exact mem_powersetCard.mpr ⟨fun i hi =>
        mem_filter.mpr ⟨mem_univ _,x,hx hi⟩,hc⟩
    exact (card_le_card hs).trans_eq (card_powersetCard _ _)
  have hu := num_le W b 1
  rw [Fintype.card_fin,Nat.choose_one_right] at hu
  have ht : H.card = 10 := by
    by_contra hh
    have he : 2*H.card.choose 2 ≤ 8*H.card := by
      have hb : H.card ≤ 9 := by omega
      generalize H.card = m at *
      interval_cases m <;> decide
    by_cases h₅ : finrank ℝ W = 5
    · have := Ten.count_formula hg hw h₅ (by omega)
      omega
    by_cases h₄ : finrank ℝ W = 4
    · obtain ⟨j,hj,hj'⟩ := hg.counts hw h₄
      have ht (u : ℕ) (hu : u ≤ 4) :
          2 + contribution 4 1 u = contribution 4 2 u := by interval_cases u <;> decide
      have hv : ∑ x, (2 + contribution 4 1 (j x)) = ∑ x, contribution 4 2 (j x) :=
        sum_congr rfl fun x _ => ht _ (hj x)
      rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← hj' 1 (by decide),
        ← hj' 2 (by decide)] at hv
      omega
    by_cases h₀ : finrank ℝ W = 0
    · have hl := hg.elementary_bound
      rw [h₀,Nat.choose_zero_right] at hl
      omega
    obtain ⟨j,hj,hj'⟩ := hg.counts hw rfl
    have hl (d u : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 3) (hu : u ≤ d) :
        1 ≤ contribution d 1 u := by interval_cases d <;> interval_cases u <;> decide
    have hv : ∑ _x : Points W b, 1 ≤ ∑ x, contribution (finrank ℝ W) 1 (j x) :=
      sum_le_sum fun x _ => hl _ _ (by omega) (by omega) (hj x)
    rw [sum_const,card_univ,smul_eq_mul,← hj' 1 (by omega)] at hv
    omega
  intro S hs
  rcases hs.eq_or_lt with h|h
  · exact faces_full (W:=W) (b:=b) (by rw [Fintype.card_fin,Nat.choose_one_right];omega) h
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Points W b) by omega)
  exact ⟨x,by rw [card_eq_zero.mp (by omega : S.card = 0)];exact empty_subset _⟩

theorem singular_cost (hw : NoRay W) (hb : ∀ i, 0 < b i) (hd : finrank ℝ W ≤ 5)
    (hn : 33 ≤ Fintype.card (Points W b)) :
    Fintype.card (Points W b) + (singular W b).card ≤ 42 := by
  obtain ⟨c,hc,hp,ht⟩ := exists_generic W b hb
  obtain ⟨e,_⟩ := ht.embedding hc hp
  have hs := all_singletons hw hc hd (hn.trans (Fintype.card_le_of_embedding e))
  have hh := split_count ht hc hp hs
  rw [one_mul] at hh
  exact hh.trans (ten_bound hw hp (Fintype.card_fin 10) hd)

variable {n : ℕ} [NeZero n]

theorem request_ten (p : Pair n 10) (hn : 33 ≤ n) (hd : finrank ℝ p.dir ≤ 5) :
    (requests (rows p)).card + 3*n ≤ 126 := by
  have h₃ : 3 ≤ n := by omega
  have hc := p.count_le h₃
  have hs := singular_cost (p.no_ray h₃) p.base_pos hd (hn.trans hc)
  have h := request_bound (by omega : 7 ≤ n) (side_small p)
  change (requests (rows p)).card ≤
    3 * (Fintype.card (Points p.dir p.base) - n) + 2 * (singular p.dir p.base).card at h
  omega

def quiet (U : Fin n → Fin 10 → ℝ) : Finset (Fin n) :=
  ((requests U).image (fun a => go a.1 a.2))ᶜ

theorem quiet_bound (p : Pair n 10) (hn : 33 ≤ n) (hd : finrank ℝ p.dir ≤ 5) :
    4*n ≤ 126 + (quiet (rows p)).card := by
  have h := request_ten p hn hd
  have he : ((requests (rows p)).image (fun a => go a.1 a.2)).card ≤
      (requests (rows p)).card := card_image_le
  rw [quiet,card_compl,Fintype.card_fin]
  omega

theorem necessary (hn : 33 ≤ n) (hf : Factors (slack n) 10) :
    ∃ F : Data n 10, (requests F.U).card + 3*n ≤ 126 ∧
      4*n ≤ 126 + (quiet F.U).card := by
  obtain ⟨p⟩ := Pair.of_factors (by omega) hf
  obtain ⟨q,hq⟩ := p.smaller (by omega)
  let F : Data n 10 := ⟨by omega,rows q,q.H,row_nonnegative q,q.h_nn,
    fun a i => (product_rev q a i).symm⟩
  exact ⟨F,request_ten q hn hq,quiet_bound q hn hq⟩

theorem thirty_three (h : Factors (slack 33) 10) :
    ∃ F : Data 33 10, (requests F.U).card ≤ 27 ∧ 6 ≤ (quiet F.U).card := by
  obtain ⟨F,hf,hg⟩ := necessary le_rfl h
  exact ⟨F,by omega,by omega⟩

/-- In dimension at most four the smaller vertex bound makes the
restriction stronger. -/
theorem request_four (p : Pair n 10) (hn : 33 ≤ n) (hd : finrank ℝ p.dir ≤ 4) :
    (requests (rows p)).card + 3*n ≤ 105 := by
  have h₃ : 3 ≤ n := by omega
  have hl := p.count_le h₃
  have hw := p.no_ray h₃
  obtain ⟨c,hc,hp,ht⟩ := exists_generic p.dir p.base p.base_pos
  obtain ⟨e,_⟩ := ht.embedding hc hp
  have hs := all_singletons hw hc (by omega) ((hn.trans hl).trans
    (Fintype.card_le_of_embedding e))
  have hh := split_count ht hc hp hs
  rw [one_mul] at hh
  have hu := hc.ten_low hw (Fintype.card_fin 10) hd
  have h := request_bound (by omega : 7 ≤ n) (side_small p)
  change (requests (rows p)).card ≤
    3 * (Fintype.card (Points p.dir p.base) - n) + 2 * (singular p.dir p.base).card at h
  omega

end RankCompetition.NR01.ContactTrace
