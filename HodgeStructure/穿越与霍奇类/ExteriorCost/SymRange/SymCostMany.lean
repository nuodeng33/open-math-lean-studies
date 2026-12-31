import SymCostTariff

namespace SymCost

open Finset
variable {n b t : ℕ} {x : Vec n} {S : Finset (Vec n)}

theorem joint_split {q l : ℕ} (h : 0<q) (h₁ : q ≤ t) (h₂ : t < q+l)
    (h₃ : t+l < n) :
    2*n.choose (t+1) ≤ n.choose q * (n-q).choose l := by
  have hi : (n-q).choose (t+1-q) ≤ (n-q).choose l :=
    choose_inside (by omega) (by omega)
  have hc : 2 ≤ (t+1).choose q := (show 2 ≤ t+1 by omega).trans
    (choose_positive h (by omega))
  calc
    _ = n.choose (t+1)*2 := Nat.mul_comm _ _
    _ ≤ n.choose (t+1)*(t+1).choose q := Nat.mul_le_mul_left _ hc
    _ = n.choose q * (n-q).choose (t+1-q) := Nat.choose_mul (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ hi

def shade (x : Vec n) (A : Finset ℚ) := univ.filter (fun i => x i ∈ A)

theorem shade_split (hs : HasPerms x S) {A : Finset ℚ} {v : ℚ}
    (hw : v ∉ A) :
    n.choose (#(shade x A)) * (n - #(shade x A)).choose (#(fibre x v)) ≤ #S := by
  let f := fun u : ℚ => if u ∈ A then (1:ℚ) else if u=v then 2 else 0
  have h : HasPerms (f ∘ x) (S.image fun y => f ∘ y) :=
    fun σ => mem_image.mpr ⟨_,hs σ,rfl⟩
  have h₁ : fibre (f ∘ x) 1 = shade x A := by
    ext i
    by_cases hi : x i ∈ A <;> by_cases hv : x i=v <;> simp_all [shade,f]
  have h₂ : fibre (f ∘ x) 2 = fibre x v := by
    ext i
    by_cases hi : x i=v
    · simp [f,hi,hw]
    · by_cases ha : x i ∈ A <;> simp [f,hi,ha]
  have hc := two_cards h (by norm_num : (1:ℚ) ≠ 2)
  rw [h₁,h₂] at hc
  exact hc.trans card_image_le

theorem small_group (hs : HasPerms x S) (h : ∀ v, #(fibre x v)+t < n)
    (hi : ∃ i, #(fibre x (x i)) ≤ t) :
    2*n.choose (t+1) ≤ #S := by
  obtain ⟨i,hi⟩ := hi
  let F := (univ.image x).powerset.filter (fun A => #(shade x A) ≤ t)
  have hh : shade x {x i} = fibre x (x i) := by ext; simp [shade]
  have hm : {x i} ∈ F := mem_filter.mpr ⟨mem_powerset.mpr
    (singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ i))),by rwa [hh]⟩
  obtain ⟨A,hA,hmx⟩ := exists_max_image F (fun A => #(shade x A)) ⟨_,hm⟩
  have hp := hmx _ hm
  rw [hh] at hp
  have hl := (card_pos.mpr ⟨i,mem_fibre.mpr rfl⟩).trans_le hp
  have he := (mem_filter.mp hA).2
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(shade x A)ᶜ by
    rw [card_compl,Fintype.card_fin];have := h (x i);omega)
  have hv : x j ∉ A := fun hj' => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,hj'⟩)
  have hu : shade x (insert (x j) A) = shade x A ∪ fibre x (x j) := by
    ext k
    simp [shade,or_comm]
  have hd : Disjoint (shade x A) (fibre x (x j)) := by
    apply disjoint_left.mpr
    exact fun k hk hk' => hv ((mem_fibre.mp hk') ▸ (mem_filter.mp hk).2)
  have hc : t < #(shade x A) + #(fibre x (x j)) := by
    by_contra! hh'
    have hg : insert (x j) A ∈ F := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset (mem_image_of_mem _ (mem_univ _))
        (mem_powerset.mp (mem_filter.mp hA).1)),?_⟩
      rwa [hu,card_union_of_disjoint hd]
    have hab := hmx _ hg
    rw [hu,card_union_of_disjoint hd] at hab
    have ho : 0 < #(fibre x (x j)) := card_pos.mpr ⟨_,mem_fibre.mpr rfl⟩
    omega
  exact (joint_split hl he hc (by have := h (x j);omega)).trans (shade_split hs hv)

theorem no_small_group (hs : HasSigns x S) (hc : #S ≤ 2*b) (ht : Threshold n t b)
    (h : ∀ v, #(fibre x v)+t < n) (hi : ∀ i, t < #(fibre x (x i))) : False := by
  have hnz : ∃ i, x i ≠ 0 := by
    by_contra! hh
    have he : fibre x 0 = univ := by ext; simp [hh]
    have := h 0
    rw [he,card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨i,hi₀⟩ := hnz
  have hi₁ := hi i
  have hu := h (x i)
  have h2 : 2*b < 2*n.choose #(fibre x (x i)) :=
    Nat.mul_lt_mul_of_pos_left (ht.1.trans_le (choose_inside hi₁ (by omega))) (by decide)
  by_cases he : #(fibre x (x i)) = #(fibre (-x) (x i))
  · have hn : fibre (-x) (x i) = fibre x (-(x i)) := by ext; simp [neg_eq_iff_eq_neg]
    rw [hn] at he
    have hv : x i ≠ -(x i) := by intro e;apply hi₀;linarith
    have hd : Disjoint (fibre x (x i)) (fibre x (-(x i))) :=
      disjoint_left.mpr fun _ ha hb => hv ((mem_fibre.mp ha).symm.trans (mem_fibre.mp hb))
    have hsum := card_le_univ (fibre x (x i) ∪ fibre x (-(x i)))
    rw [card_union_of_disjoint hd,Fintype.card_fin] at hsum
    by_cases eq : 2*#(fibre x (x i))=n
    · have hper := perms_card hs.1 (x i)
      rw [show #(fibre x (x i))=n/2 by omega] at hper
      exact (ht.2 (by omega)).not_ge (hper.trans hc)
    have hx := two_cards hs.1 hv
    have htwo := choose_positive (n:=n-#(fibre x (x i)))
      (k:=#(fibre x (-(x i)))) (by omega) (by omega)
    rw [Nat.mul_comm 2 (n.choose _)] at h2
    exact h2.not_ge ((Nat.mul_le_mul_left _ (show 2 ≤ _ from
      (show 2 ≤ n-#(fibre x (x i)) by omega).trans htwo)).trans (hx.trans hc))
  · exact h2.not_ge ((count_both_signs hs _ he).trans hc)

theorem orbit_many (hs : HasSigns x S) (hc : #S ≤ 2*b) (ht : Threshold n t b) :
    ∃ v : ℚ, n ≤ #(fibre x v) + t := by
  by_contra! h
  by_cases hi : ∃ i, #(fibre x (x i)) ≤ t
  · exact (Nat.mul_lt_mul_of_pos_left ht.1 (by decide : 0<2)).not_ge
      ((small_group hs.1 h hi).trans hc)
  push Not at hi
  exact no_small_group hs hc ht h hi

end SymCost
