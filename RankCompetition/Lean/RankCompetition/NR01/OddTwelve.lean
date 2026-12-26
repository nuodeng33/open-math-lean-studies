module

public import RankCompetition.NR01.OddNear

/-!
# Twelve-coordinate slices

In dimensions six and seven the upper count is the same, namely 112.
The estimate for dimension seven counts pairs and triples through a label.
At 111 distinct outputs both original slices are simple.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

def through (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (k : ℕ) (i : I) :=
  ((faces W b k).filter fun S => i ∈ S).card

def adjacent (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (i : I) :=
  univ.filter fun j => j ≠ i ∧ ∃ x : Points W b, i ∈ active x.val ∧ j ∈ active x.val

theorem through_sum (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (k : ℕ) :
    ∑ i, through W b k i = k * num W b k := by
  simp only [through,card_filter]
  rw [sum_comm]
  have aux (S : Finset I) (h : S ∈ faces W b k) :
      ∑ i, (if i ∈ S then 1 else 0 : ℕ) = k := by
    rw [← card_filter]
    simpa using (mem_faces.mp h).1
  rw [sum_congr rfl aux, sum_const,smul_eq_mul,mul_comm]
  rfl

theorem through_two (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (i : I) :
    through W b 2 i = (adjacent W b i).card := by
  symm
  refine card_bij (fun j _ => ({i,j} : Finset I)) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hne,x,hi,hj'⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_faces.mpr ⟨by simp [hne.symm],x,
      insert_subset hi (singleton_subset_iff.mpr hj')⟩, by simp⟩
  · intro j hj l _ e
    have hm : j ∈ ({i,l} : Finset I) := by rw [← e]; simp
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (mem_filter.mp hj).2.1)
  · intro S hS
    obtain ⟨hs,hi⟩ := mem_filter.mp hS
    obtain ⟨hc,x,hx⟩ := mem_faces.mp hs
    have h₁ := card_erase_add_one hi
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (S.erase i).card = 1 by omega)
    have hmem : j ∈ S.erase i := by rw [hj]; simp
    obtain ⟨ne,hjs⟩ := mem_erase.mp hmem
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,ne,x,hx hi,hx hjs⟩,?_⟩
    rw [← hj,insert_erase hi]

theorem through_three (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (i : I) :
    through W b 3 i ≤ (through W b 2 i).choose 2 := by
  rw [through_two, ← card_powersetCard]
  let s := (faces W b 3).filter fun S => i ∈ S
  have hmap : Set.MapsTo (fun S : Finset I => S.erase i) ↑s
      ↑((adjacent W b i).powersetCard 2) := by
    intro S hS
    obtain ⟨hs,hi⟩ := mem_filter.mp hS
    obtain ⟨hc,x,hx⟩ := mem_faces.mp hs
    have h₁ := card_erase_add_one hi
    refine mem_powersetCard.mpr ⟨?_,by change (S.erase i).card = 2; omega⟩
    intro j hj
    obtain ⟨ne,hjs⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨mem_univ _,ne,x,hx hi,hx hjs⟩
  refine card_le_card_of_injOn _ hmap ?_
  intro S hS T hT e
  simpa only [insert_erase (mem_filter.mp hS).2,insert_erase (mem_filter.mp hT).2] using
    congrArg (insert i) e

theorem through_one (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) (i : I) :
    through W b 1 i ≤ 1 := by
  have h (S : Finset I) (hs : S ∈ (faces W b 1).filter fun T => i ∈ T) :
      S = {i} := by
    obtain ⟨ha,hi⟩ := mem_filter.mp hs
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
      (by rw [(mem_faces.mp ha).1, card_singleton])).symm
  exact card_le_one.mpr fun S hs T ht => (h S hs).trans (h T ht).symm

theorem through_weight (hg : Generic W b) (hd : finrank ℝ W = 7)
    (hr : Fintype.card I = 12) (i : I) :
    2 * through W b 3 i + 60 * through W b 1 i ≤ 14 * through W b 2 i + 16 := by
  have hhi : through W b 2 i ≤ 11 := by
    rw [through_two]
    have he : adjacent W b i ⊆ univ.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨(mem_filter.mp hj).2.1,mem_univ _⟩
    refine (card_le_card he).trans ?_
    rw [card_erase_of_mem (mem_univ _),card_univ,hr]
  have hlo : 0 < through W b 1 i → 6 ≤ through W b 2 i := by
    intro hp
    obtain ⟨S,hS⟩ := card_pos.mp hp
    obtain ⟨hs,hi⟩ := mem_filter.mp hS
    obtain ⟨_,x,hx⟩ := mem_faces.mp hs
    have hm : (active x.val).erase i ⊆ adjacent W b i := by
      intro j hj
      obtain ⟨ne,hja⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨mem_univ _,ne,x,hx hi,hja⟩
    rw [through_two]
    refine le_trans ?_ (card_le_card hm)
    rw [card_erase_of_mem (hx hi), (hg.basis x.property).card, hd]
  have aux (j : ℕ) (hle : j ≤ 11) (hlo' : 0 < through W b 1 i → 6 ≤ j) :
      2 * j.choose 2 + 60 * through W b 1 i ≤ 14 * j + 16 := by
    have := through_one W b i
    interval_cases j <;> norm_num [Nat.choose_two_right] <;> omega
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (through_three W b i)) _).trans
    (aux _ hhi hlo)

private theorem seven_arithmetic {j : ℕ} (hj : j ≤ 7) :
    2 + 8 * contribution 7 2 j + 40 * contribution 7 0 j =
      2 * contribution 7 3 j + 20 * contribution 7 1 j := by
  interval_cases j <;> decide

theorem Generic.seven_count (hg : Generic W b) (hW : NoRay W) (hd : finrank ℝ W = 7) :
    Fintype.card (Points W b) + 8 * num W b 2 + 40 * num W b 0 =
      2 * num W b 3 + 20 * num W b 1 := by
  obtain ⟨j,hj,hh⟩ := hg.counts hW hd
  have he : ∑ x, (2 + 8 * contribution 7 2 (j x) + 40 * contribution 7 0 (j x)) =
      ∑ x, (2 * contribution 7 3 (j x) + 20 * contribution 7 1 (j x)) :=
    sum_congr rfl fun x _ => seven_arithmetic (hj x)
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum] at he
  rw [← hh 1 (by decide), ← hh 2 (by decide), ← hh 0 (by decide),
    ← hh 3 (by decide)] at he
  omega

theorem Generic.seven_full (hg : Generic W b) (hW : NoRay W)
    (hr : Fintype.card I = 12) (hd : finrank ℝ W = 7)
    (hv : 111 ≤ Fintype.card (Points W b)) :
    Fintype.card (Points W b) = 112 ∧ num W b 2 = 66 ∧ num W b 3 = 220 := by
  have hz : num W b 0 = 1 := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Points W b) by omega)
    have hpos : 0 < num W b 0 :=
      card_pos.mpr ⟨∅,mem_faces.mpr ⟨rfl,x,empty_subset _⟩⟩
    have h := num_le W b 0
    rw [Nat.choose_zero_right] at h
    omega
  have h := hg.seven_count hW hd
  have hsum := sum_le_sum (s := (univ : Finset I))
    (fun i _ => through_weight hg hd hr i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const,
    smul_eq_mul,card_univ,hr,through_sum,through_sum,through_sum] at hsum
  have h₁ := num_le W b 1
  have h₂ := num_le W b 2
  have h₃ := num_le W b 3
  rw [hr,Nat.choose_one_right] at h₁
  rw [hr,show Nat.choose 12 2 = 66 by decide] at h₂
  rw [hr,show Nat.choose 12 3 = 220 by decide] at h₃
  omega

theorem Generic.six_near (hg : Generic W b) (hW : NoRay W)
    (hr : Fintype.card I = 12) (hd : finrank ℝ W = 6)
    (hv : 111 ≤ Fintype.card (Points W b)) :
    Fintype.card (Points W b) ≤ 112 ∧ num W b 2 = 66 := by
  have h := hg.six_count hW hd
  have h₁ := num_le W b 1
  have h₂ := num_le W b 2
  rw [hr,Nat.choose_one_right] at h₁
  rw [hr,show Nat.choose 12 2 = 66 by decide] at h₂
  have hi := incidence W b 2
  rw [hr] at hi
  norm_num at hi
  omega

end RankCompetition.NR01.Odd.Slice
