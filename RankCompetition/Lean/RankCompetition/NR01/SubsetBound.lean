module

public import RankCompetition.NR01.Curve
public import RankCompetition.NR01.SubsetPair

/-!
A uniform upper bound on the number of columns handled by any one
nonnegative dictionary of width three through twelve. The bound applies
before assigning targets, even for disconnected column subsets.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Module Finset
open scoped Classical
namespace RankCompetition.NR01.Restriction
open RankCompetition.NR01.Odd
open Slice

/-- The smaller of the two section dimensions is at most (r+1)/2.
Only the values for 3 ≤ r ≤ 12 are used below. -/
def capacity (r : ℕ) : ℕ :=
  if r ≤ 4 then r else if r ≤ 6 then 2*r-4 else if r = 7 then 14
  else if r = 8 then 20 else if r = 9 then 30 else if r = 10 then 42
  else if r = 11 then 77 else 112

variable {K : Type*} [Fintype K] {W : Submodule ℝ (K → ℝ)} {b : K → ℝ} {r n j : ℕ}

private theorem zero_face (hb : ∀ i, 0 < b i) : num W b 0 = 1 := by
  refine le_antisymm (by simpa using num_le W b 0) (card_pos.mpr ?_)
  obtain ⟨v,_⟩ := vertex_above (W:=W) (b:=b) (x:=b)
    ⟨by simp,fun i => (hb i).le⟩
  exact ⟨∅,mem_faces.mpr ⟨rfl,v,empty_subset _⟩⟩

private theorem at_most_two (hg : Generic W b) (hW : NoRay W)
    (hd : finrank ℝ W ≤ 2) :
    Fintype.card (Points W b) ≤ Fintype.card K + (if finrank ℝ W = 0 then 1 else 0) := by
  by_cases ht : finrank ℝ W = 0
  · refine hg.elementary_bound.trans ?_
    rw [ht, Nat.choose_zero_right]
    simp
  by_cases he : finrank ℝ W = 1
  · exact hg.elementary_bound.trans (by rw [he,Nat.choose_one_right]; omega)
  have hd' : finrank ℝ W = 2 := by omega
  obtain ⟨k,hk,h⟩ := hg.counts hW hd'
  have hc : ∀ i ≤ 2, contribution 2 1 i = 2 := by
    intro i hi; interval_cases i <;> decide
  have heq := h 1 (by decide)
  simp only [fun x => hc (k x) (hk x),sum_const,card_univ,smul_eq_mul] at heq
  have hi := num_le W b 1
  rw [Nat.choose_one_right] at hi
  omega

private theorem three (hg : Generic W b) (hW : NoRay W) (hb : ∀ i, 0 < b i)
    (hd : finrank ℝ W = 3) :
    Fintype.card (Points W b) + 4 = 2 * num W b 1 := by
  obtain ⟨k,hk,h⟩ := hg.counts hW hd
  have hc : ∀ i ≤ 3, 1 + 2 * contribution 3 0 i = contribution 3 1 i := by
    intro i hi; interval_cases i <;> decide
  have he : ∑ x, (1 + 2 * contribution 3 0 (k x)) = ∑ x, contribution 3 1 (k x) :=
    sum_congr rfl fun x _ => hc _ (hk x)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,
    ← h 0 (by decide),← h 1 (by decide),zero_face hb] at he
  omega

private theorem four (hg : Generic W b) (hW : NoRay W)
    (hd : finrank ℝ W = 4) :
    Fintype.card (Points W b) + num W b 1 = num W b 2 := by
  obtain ⟨k,hk,h⟩ := hg.counts hW hd
  have hc : ∀ i ≤ 4, 2 + contribution 4 1 i = contribution 4 2 i := by
    intro i hi; interval_cases i <;> decide
  have he : ∑ x, (2 + contribution 4 1 (k x)) = ∑ x, contribution 4 2 (k x) :=
    sum_congr rfl fun x _ => hc _ (hk x)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,
    ← h 1 (by decide),← h 2 (by decide)] at he
  omega

private theorem five (hg : Generic W b) (hW : NoRay W) (hb : ∀ i, 0 < b i)
    (hd : finrank ℝ W = 5) :
    Fintype.card (Points W b) + 6 * num W b 1 = 2 * num W b 2 + 12 := by
  obtain ⟨k,hk,h⟩ := hg.counts hW hd
  have hc : ∀ i ≤ 5, 2 + 6 * contribution 5 1 i =
      2 * contribution 5 2 i + 12 * contribution 5 0 i := by
    intro i hi; interval_cases i <;> decide
  have he : ∑ x, (2 + 6 * contribution 5 1 (k x)) =
      ∑ x, (2 * contribution 5 2 (k x) + 12 * contribution 5 0 (k x)) :=
    sum_congr rfl fun x _ => hc _ (hk x)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,
    sum_add_distrib,← mul_sum,← mul_sum,← h 1 (by decide),← h 2 (by decide),
    ← h 0 (by decide),zero_face hb] at he
  omega

theorem count (hW : NoRay W) (hb : ∀ i, 0 < b i) (hk : Fintype.card K ≤ r)
    (hl : 3 ≤ r) (hr : r ≤ 12) (hd : 2 * finrank ℝ W ≤ r + 1) :
    Fintype.card (Points W b) ≤ capacity r := by
  obtain ⟨c,hg,hp,ht⟩ := exists_generic W b hb
  obtain ⟨e,_⟩ := ht.embedding hg hp
  refine (Fintype.card_le_of_embedding e).trans ?_
  by_cases h₂ : finrank ℝ W ≤ 2
  · by_cases h₀ : finrank ℝ W = 0
    · apply hg.elementary_bound.trans
      rw [h₀,Nat.choose_zero_right]
      unfold capacity
      split_ifs <;> omega
    have h := at_most_two hg hW h₂
    rw [ite_eq_right h₀,add_zero] at h
    unfold capacity
    split_ifs <;> omega
  have h₁ := num_le W c 1
  rw [Nat.choose_one_right] at h₁
  have h₁' := (incidence W c 1).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hk 1))
  have h₃ := (incidence W c 2).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hk 2))
  rcases (show finrank ℝ W = 3 ∨ finrank ℝ W = 4 ∨ finrank ℝ W = 5 ∨ finrank ℝ W = 6
      by omega) with h|h|h|h
  · have hh := three hg hW hp h
    unfold capacity
    split_ifs <;> omega
  · have hh := four hg hW h
    have : 7 ≤ r := by omega
    interval_cases r <;> norm_num [capacity] at h₁' ⊢ <;> omega
  · have hh := five hg hW hp h
    have : 9 ≤ r := by omega
    interval_cases r <;> norm_num [capacity] at h₁' ⊢ <;> omega
  · have hh := hg.six_count hW h
    have : 11 ≤ r := by omega
    interval_cases r <;> norm_num [capacity] at h₁' h₃ ⊢ <;> omega

theorem column_bound {J : Type*} [Fintype J] {u : J → Fin n}
    (hu : Function.Injective u) (hn : 3 ≤ n) (hl : 3 ≤ r) (hr : r ≤ 12)
    (h : Factors (restricted u) r) : Fintype.card J ≤ capacity r := by
  by_cases hs : 3 ≤ Fintype.card J
  · let : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨s,⟨p⟩⟩ := trim u h
    let : Nonempty s := p.available hn
    have hk : Fintype.card s ≤ r := by simpa using card_le_univ s
    have ht := p.balanced
    have hu' := p.U.dimension
    have hh := p.H.dimension
    by_cases he : 2 * finrank ℝ p.H.dir ≤ r + 1
    · exact (p.count_H hu hn).trans (count p.H.no_ray p.H.base_pos hk hl hr he)
    exact (p.count_U hu hs hn).trans (count p.U.no_ray p.U.base_pos hk hl hr (by omega))
  unfold capacity
  split_ifs <;> omega

theorem menu_bound (hn : 3 ≤ n) (hj : 1 ≤ j) (hl : 3 ≤ r) (hr : r ≤ 12)
    (h : menuValue (slack n) r j = 0) : n ≤ j * capacity r := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨D,σ,a,ha⟩ := outputs_mem.mp ((menuValue_zero_iff _ r hj).mp h)
  let s (q : Fin j) := univ.filter fun l => σ l = q
  have bound (q : Fin j) : (s q).card ≤ capacity r := by
    let u : s q → Fin n := Subtype.val
    rw [← Fintype.card_coe]
    apply column_bound (u:=u) Subtype.val_injective hn hl hr
    refine ⟨fun i k => (D q i k).val, fun k l => (a l k).val,
      fun _ _ => (D ..).property.1, fun _ _ => (a ..).property.1, ?_⟩
    intro i l
    have eq : σ l = q := (mem_filter.mp l.property).2
    have hw := ha l
    rw [eq] at hw
    exact (congrFun hw i).symm
  have hc := sum_le_sum (s:=univ) (fun q _ => bound q)
  unfold s at hc
  rw [sum_card_fiberwise_eq_card_filter] at hc
  simpa using hc

end RankCompetition.NR01.Restriction
