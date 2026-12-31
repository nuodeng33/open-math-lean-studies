import SymCostOrbit

namespace SymCost
open Finset

variable {n : ℕ} {x : Vec n} {S : Finset (Vec n)}

theorem choose_step {a b : ℕ} (ha : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction ha with
  | refl => exact le_rfl
  | step _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_inside {k a : ℕ} (ha : a ≤ k) (hb : k + a ≤ n) :
    n.choose a ≤ n.choose k := by
  by_cases h : k ≤ n / 2
  · exact choose_step ha h
  · rw [← Nat.choose_symm (show k ≤ n by omega)]
    apply choose_step <;> omega

theorem choose_positive {k : ℕ} (ha : 0 < k) (hb : k < n) :
    n ≤ n.choose k := by
  simpa only [Nat.choose_one_right] using choose_inside (n := n) (a := 1) ha hb

theorem three_size {k l : ℕ} (ha : 0 < k) (hb : 0 < l) (hc : k + l < n) :
    n * (n - 1) ≤ n.choose k * (n - k).choose l := by
  have h₁ := choose_positive (n := n - 1) ha (by omega)
  have h₂ := choose_positive (n := n - k) hb (by omega)
  have he : n.choose k * (n - k) = (n - 1).choose k * n := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using
      (Nat.choose_mul_succ_eq (n - 1) k).symm
  calc
    _ = (n - 1) * n := Nat.mul_comm _ _
    _ ≤ (n - 1).choose k * n := Nat.mul_le_mul_right _ h₁
    _ = n.choose k * (n - k) := he.symm
    _ ≤ _ := Nat.mul_le_mul_left _ h₂

theorem three_values (hs : HasPerms x S) {i j l : Fin n}
    (hij : x i ≠ x j) (hil : x i ≠ x l) (hjl : x j ≠ x l) :
    n * (n-1) ≤ #S := by
  have hd : Disjoint (fibre x (x i)) (fibre x (x j)) := by
    apply disjoint_left.mpr
    intro k hk hk'
    exact hij ((mem_fibre.mp hk).symm.trans (mem_fibre.mp hk'))
  have hu : fibre x (x i) ∪ fibre x (x j) ⊂ univ := by
    refine ⟨subset_univ _,fun h => ?_⟩
    have hm := h (mem_univ l)
    rcases mem_union.mp hm with hm|hm
    · exact hil (mem_fibre.mp hm).symm
    · exact hjl (mem_fibre.mp hm).symm
  have ht := card_lt_card hu
  rw [card_union_of_disjoint hd, card_univ, Fintype.card_fin] at ht
  exact (three_size (card_pos.mpr ⟨i,mem_fibre.mpr rfl⟩)
    (card_pos.mpr ⟨j,mem_fibre.mpr rfl⟩) ht).trans (two_cards hs hij)

theorem count_both_signs (hs : HasSigns x S) (v : ℚ)
    (h : #(fibre x v) ≠ #(fibre (-x) v)) :
    2 * n.choose (#(fibre x v)) ≤ #S := by
  let A := S.filter fun y => #(fibre y v) = #(fibre x v)
  let B := S.filter fun y => ¬ (#(fibre y v) = #(fibre x v))
  have hp : HasPerms x A := fun σ => mem_filter.mpr ⟨hs.1 σ,fibre_size x v σ⟩
  have hn : HasPerms (-x) B := fun σ =>
    mem_filter.mpr ⟨hs.2 σ, fun he => h (he.symm.trans (fibre_size (-x) v σ))⟩
  have hneg : fibre (-x) (-v) = fibre x v := by ext; simp
  have h₁ := perms_card hp v
  have h₂ := perms_card hn (-v)
  rw [hneg] at h₂
  have hab : #A + #B = #S := card_filter_add_card_filter_not _
  omega

theorem binary_size (hs : HasSigns x S) {v w : ℚ} (hv : v ≠ 0) (hne : v ≠ w)
    (ht : ∀ i, x i = v ∨ x i = w)
    (h₁ : 2 ≤ #(fibre x v)) (h₂ : 2 ≤ #(fibre x w)) : cut n ≤ #S := by
  have hsum : #(fibre x v) + #(fibre x w) = n := by
    have h : fibre x w = univ.filter fun i => ¬ x i = v := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_fibre]
      rcases ht i with he|he <;> simp [he,hne,Ne.symm hne]
    rw [h]
    unfold fibre
    rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
  by_cases eq : #(fibre x v) = #(fibre x w)
  · have h := perms_card hs.1 v
    rw [show #(fibre x v) = n/2 by omega] at h
    rw [cut,ite_eq_left (show n % 2 = 0 by omega)]
    exact (min_le_right _ _).trans h
  have hi : #(fibre x v) ≠ #(fibre (-x) v) := by
    by_cases e : -w = v
    · have h : fibre (-x) v = fibre x w := by rw [← e];ext;simp
      rwa [h]
    · have h : fibre (-x) v = ∅ := by
        ext i
        rcases ht i with he|he <;> simp [he,e,neg_eq_self,hv]
      rw [h, card_empty]
      omega
  refine (min_le_left _ _).trans ?_
  rw [← Nat.two_mul_choose_two]
  exact (Nat.mul_le_mul_left 2 (choose_inside h₁ (by omega))).trans (count_both_signs hs v hi)

theorem exceptional {v w : ℚ} (ht : ∀ i, x i = v ∨ x i = w) (i : Fin n)
    (hi : x i = v) (h : #(fibre x v) ≤ 1) : Single x := by
  refine ⟨w,i,fun j hj => ?_⟩
  rcases ht j with e | e
  · exact (hj (card_le_one.mp h j (mem_fibre.mpr e) i (mem_fibre.mpr hi))).elim
  · exact e

theorem orbit_single (hs : HasSigns x S) (hc : #S < cut n) : Single x := by
  have hn : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    subst n
    simp [cut] at hc
  let i : Fin n := ⟨0,hn⟩
  by_cases eq : ∀ j, x j = x i
  · exact ⟨x i,i,fun j _ => eq j⟩
  obtain ⟨j,hj⟩ := not_forall.mp eq
  change x j ≠ x i at hj
  have two : ∀ k, x k = x i ∨ x k = x j := by
    intro k
    by_contra! h
    have h3 := three_values hs.1 hj.symm h.1.symm h.2.symm
    exact hc.not_ge ((min_le_left _ _).trans h3)
  by_cases a : #(fibre x (x i)) ≤ 1
  · exact exceptional two i rfl a
  by_cases b : #(fibre x (x j)) ≤ 1
  · exact exceptional (fun k => (two k).symm) j rfl b
  by_cases hi : x i = 0
  · have H : x j ≠ 0 := hi ▸ hj
    exact (hc.not_ge (binary_size hs H hj (fun k => (two k).symm)
      (by omega) (by omega))).elim
  · exact (hc.not_ge (binary_size hs hi hj.symm two (by omega) (by omega))).elim

end SymCost
