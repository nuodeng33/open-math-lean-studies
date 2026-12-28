import SignEnergy

/-! Counting and double counting for four blocks of five slots. -/
noncomputable section
open Finset
open scoped Classical
namespace SignEnergy

abbrev Hue := Fin 4
abbrev Cell := Hue × Fin 5
abbrev Mask := Finset Cell

def flipCell (p : Cell) (A : Mask) : Mask :=
  if p ∈ A then A.erase p else insert p A

theorem flipCell_twice (p : Cell) : Function.Involutive (flipCell p) := by
  intro A
  by_cases h : p ∈ A <;> simp [flipCell,h]

def row (A : Mask) (j : Hue) : Mask := A.filter (fun p => p.1 = j)

def parities (A : Mask) : Finset Hue := univ.filter (fun j => ¬Even (row A j).card)

theorem mem_parities {A : Mask} {j : Hue} :
    j ∈ parities A ↔ ¬Even (row A j).card := by simp [parities]

theorem flip_parity (p : Cell) (A : Mask) (j : Hue) :
    j ∈ parities (flipCell p A) ↔
    if j = p.1 then j ∉ parities A else j ∈ parities A := by
  simp only [mem_parities, flipCell, row]
  by_cases hp : p ∈ A
  · rw [ite_eq_left hp,filter_erase]
    by_cases he : j = p.1
    · subst j
      have hm : p ∈ A.filter (fun q => q.1 = p.1) := mem_filter.mpr ⟨hp,rfl⟩
      have hl := card_pos.mpr (show (A.filter (fun q => q.1 = p.1)).Nonempty from ⟨p,hm⟩)
      rw [card_erase_of_mem hm,ite_eq_left rfl]
      simp only [Nat.even_iff]
      omega
    · rw [ite_eq_right he,erase_eq_of_notMem (by simp [Ne.symm he])]
  · rw [ite_eq_right hp,filter_insert]
    by_cases he : j = p.1
    · subst j
      simp [hp,Nat.even_add_one]
    · simp [he,Ne.symm he]

def bucket (B : Finset Hue) : Finset Mask :=
  univ.filter fun A => parities A = B

theorem flip_bucket (j : Hue) (B : Finset Hue) (hj : j ∉ B) :
    (bucket (insert j B)).card = (bucket B).card := by
  let p := (j,(0:Fin 5))
  apply card_equiv (flipCell_twice p).toPerm
  intro A
  change A ∈ bucket (insert j B) ↔ flipCell p A ∈ bucket B
  simp only [bucket,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    ext k
    rw [flip_parity, h]
    by_cases he : k = j <;> simp [p,he,hj]
  · intro h
    rw [← flipCell_twice p A]
    ext k
    rw [flip_parity, h]
    by_cases he : k = j <;> simp [p,he,hj]

private theorem same_count {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (b : β)
    (h : ∀ j, #{a | f a = j} = #{a | f a = b}) :
    Fintype.card β * #{a | f a = b} = Fintype.card α := by
  have hs := sum_fiberwise (univ : Finset α) f (fun _ => (1:ℕ))
  simpa only [sum_const,smul_eq_mul,mul_one,card_univ,h] using hs

theorem bucket_size (B : Finset Hue) : (bucket B).card = 65536 := by
  have hz (C : Finset Hue) : (bucket C).card = (bucket ∅).card := by
    induction C using Finset.induction_on with
    | empty => rfl
    | @insert j C hj ih => rw [flip_bucket j C hj,ih]
  have hs : Fintype.card (Finset Hue) * (bucket B).card = Fintype.card Mask :=
    same_count parities B fun j => (hz j).trans (hz B).symm
  have ht : Fintype.card (Finset Hue) = 16 := by
    rw [Fintype.card_finset,Fintype.card_fin]
    rfl
  have hm : Fintype.card Mask = 1048576 := by
    rw [Fintype.card_finset,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    rfl
  rw [ht,hm] at hs
  exact (show ∀ n : ℕ, 16*n = 1048576 → n = 65536 by intro n; omega) _ hs

theorem row_total (A : Mask) : ∑ j, (row A j).card = A.card := by
  simpa [row] using sum_fiberwise A Prod.fst (fun _ => (1:ℕ))

theorem even_size (A : Mask) (h : parities A = ∅) : Even A.card := by
  rw [← row_total]
  have hE (j : Hue) : Even (row A j).card := by
    by_contra hn
    have hj : j ∈ parities A := mem_parities.mpr hn
    simp [h] at hj
  choose f hf using hE
  exact ⟨∑ j, f j, by simp_rw [hf]; rw [sum_add_distrib]⟩

def twoRows : Finset Mask := univ.filter fun A => parities A = ∅ ∧ A.card = 2

theorem two_count : twoRows.card ≤ 40 := by
  let t (j : Hue) := powersetCard 2 (row univ j)
  have sub : twoRows ⊆ univ.biUnion t := by
    intro A h
    obtain ⟨_,ha,hc⟩ := mem_filter.mp h
    obtain ⟨p,q,hn,rfl⟩ := card_eq_two.mp hc
    have hpq : q.1 = p.1 := by
      by_contra hq
      have hp : p.1 ∈ parities {p,q} := by
        rw [mem_parities]
        have he : row {p,q} p.1 = {p} := by
          ext t
          simp only [row,mem_filter,mem_insert,mem_singleton]
          grind
        rw [he,card_singleton]
        decide
      simp [ha] at hp
    apply mem_biUnion.mpr
    refine ⟨p.1,mem_univ _,mem_powersetCard.mpr ⟨?_,hc⟩⟩
    intro a h₁
    simp only [mem_insert,mem_singleton] at h₁
    rcases h₁ with rfl|rfl <;> simp [row,hpq]
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have hh (j : Hue) : (row univ j).card = 5 := by
    have he : row univ j = (univ : Finset (Fin 5)).image (fun a => (j,a)) := by
      ext ⟨k,a⟩
      simp [row,eq_comm]
    rw [he,card_image_of_injective _ (by intro a b h; exact (Prod.mk.inj h).2)]
    simp
  simp only [t,card_powersetCard,hh,sum_const,card_univ,smul_eq_mul,Hue,Fintype.card_fin]
  decide

theorem weighted_shift (f : Mask → ℝ) (G : Hue → Mask → ℝ)
    (hv : ∀ j A, 0 ≤ G j A)
    (hz : ∀ j A, row A j = ∅ → G j A = 0)
    (he : ∀ p A, p ∈ A → f A ≤ G p.1 (A.erase p)) :
    (∑ A : Mask, (A.card : ℝ) * f A) ≤ 4 * ∑ j, ∑ B : Mask, G j B := by
  have hf (A : Mask) : (A.card : ℝ) * f A =
      ∑ p : Cell, if p ∈ A then f A else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hf]
  rw [sum_comm]
  have same (p : Cell) : (∑ A : Mask, if p ∈ A then f A else 0)
      ≤ ∑ B : Mask, if p ∉ B then G p.1 B else 0 := by
    trans ∑ A : Mask, if p ∈ A then G p.1 (A.erase p) else 0
    · refine sum_le_sum (fun A _ => ?_)
      split
      next hp => exact he p A hp
      next => exact le_rfl
    · apply le_of_eq
      apply Fintype.sum_equiv (flipCell_twice p).toPerm
      intro A
      change (if p ∈ A then G p.1 (A.erase p) else 0) =
        if p ∉ flipCell p A then G p.1 (flipCell p A) else 0
      by_cases h : p ∈ A <;> simp [flipCell,h]
  apply (sum_le_sum (s := univ) fun p _ => same p).trans
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro j _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro B _
  change (∑ i : Fin 5, if (j,i) ∉ B then G j B else 0) ≤ 4 * G j B
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  by_cases h : row B j = ∅
  · simp [hz j B h]
  have hlt : (univ.filter fun t : Fin 5 => (j,t) ∉ B).card < (univ : Finset (Fin 5)).card := by
    apply card_lt_card
    refine ⟨filter_subset _ _,?_⟩
    obtain ⟨⟨k,t⟩,hkt⟩ := nonempty_of_ne_empty h
    obtain ⟨hb,heq⟩ := mem_filter.mp hkt
    change k = j at heq
    subst k
    intro hs
    exact (mem_filter.mp (hs (mem_univ t))).2 hb
  rw [card_univ,Fintype.card_fin] at hlt
  apply mul_le_mul_of_nonneg_right _ (hv j B)
  exact_mod_cast (Nat.le_of_lt_succ hlt)

theorem base_count (B : Finset Hue) :
    (∑ A : Mask, if parities A = B then (1:ℝ) else 0) = 65536 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change ((bucket B).card : ℝ) = _
  rw [bucket_size]
  norm_num

theorem empty_par : parities ∅ = ∅ := by
  ext j
  simp [mem_parities,row]

theorem erase_par (A : Mask) (p : Cell) (hp : p ∈ A) :
    parities A = ∅ ↔ parities (A.erase p) = {p.1} := by
  have h (j : Hue) : j ∈ parities (A.erase p) ↔
      if j = p.1 then j ∉ parities A else j ∈ parities A := by
    simpa only [flipCell,ite_eq_left hp] using flip_parity p A j
  constructor
  · intro ha
    ext j
    rw [h,ha]
    by_cases h₁ : j = p.1 <;> simp [h₁]
  · intro ha
    ext j
    have he := h j
    rw [ha] at he
    by_cases h₁ : j = p.1
    · subst j
      simp at he
      simpa using he
    · simpa [h₁] using he.symm

theorem count_charge {f : Mask → ℝ} {p : ℝ} (hn : 0 ≤ p)
    (hf : ∀ A, 0 ≤ f A) (h0 : ∀ A, parities A ≠ ∅ → f A = 0)
    (h2 : ∀ A ∈ twoRows, f A ≤ p) :
    4 * (∑ A, f A) ≤ (∑ A, (A.card : ℝ)*f A) + 4 * f ∅ + 80*p := by
  have hA (A : Mask) :
      4*f A ≤ (A.card : ℝ)*f A + (if A=∅ then 4*f ∅ else 0) +
        (if A ∈ twoRows then 2*p else 0) := by
    by_cases h : parities A = ∅
    · have e := even_size A h
      by_cases he : A = ∅
      · subst A
        simp [twoRows]
      by_cases hc : A.card = 2
      · have ht : A ∈ twoRows := mem_filter.mpr ⟨mem_univ _,h,hc⟩
        rw [ite_eq_left ht, ite_eq_right he,hc]
        push_cast
        linarith [h2 A ht]
      · have hp := card_pos.mpr (nonempty_of_ne_empty he)
        have hc' : 4 ≤ A.card := by rw [Nat.even_iff] at e; omega
        have hq : (4:ℝ) ≤ A.card := by exact_mod_cast hc'
        rw [ite_eq_right he,add_zero]
        exact (mul_le_mul_of_nonneg_right hq (hf A)).trans
          (le_add_of_nonneg_right (by split <;> positivity))
    · have ht : A ∉ twoRows := fun hx => h (mem_filter.mp hx).2.1
      have he : A ≠ ∅ := fun he => h (he ▸ empty_par)
      rw [ite_eq_right ht,ite_eq_right he,h0 A h]
      simp
  rw [mul_sum]
  apply (sum_le_sum (s := univ) fun A _ => hA A).trans
  rw [sum_add_distrib,sum_add_distrib,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  simp only [sum_ite_eq',mem_univ,ite_true]
  have hh : (twoRows.card:ℝ) ≤ 40 := by exact_mod_cast two_count
  linarith [mul_le_mul_of_nonneg_right hh hn]

end SignEnergy
