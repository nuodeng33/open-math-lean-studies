import SymCostBlocks

namespace SymCost
open Finset

variable {n b A B r s k p q : ℕ} {P : Finset (Fin n)}

noncomputable def recipe (P : Finset (Fin n)) (A B p q : ℕ) :=
  repeatRows p (plus P) ++ repeatRows q (minus P) ++ adjust (A*p) (B*q)

theorem recipe_size (hA : #P = A+1) (hB : #Pᶜ = B+1) (e : p+q+s=r) :
    (recipe P A B p q).length + s = r + 2*max (A*p) (B*q) := by
  simp only [recipe, List.length_append,repeat_length,plus,minus,List.length_map,
    length_toList,hA,hB,adjust,List.length_replicate]
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one,Nat.mul_comm p A,Nat.mul_comm q B]
  omega

theorem recipe_light (hn : n ≤ b) (hb : 0 < b) (P : Finset (Fin n)) (A B p q : ℕ) :
    ∀ x ∈ recipe P A B p q, Light b x := by
  intro x hx
  rcases List.mem_append.mp hx with hw|hw
  · rcases List.mem_append.mp hw with hp|hq
    · exact repeat_light (plus_light hn P) p x hp
    · exact repeat_light (minus_light hn P) q x hq
  · exact adjust_light hb _ _ _ hw

theorem recipe_sum (hA : #P = A+1) (hB : #Pᶜ = B+1) (e : p+q+s=r) (i : Fin n) :
    cost (recipe P A B p q) i + cost (List.replicate s (vector P)) i =
      if i ∈ P then (r : ℚ) else -(r : ℚ) := by
  rw [recipe,cost_append,cost_append,repeat_cost,repeat_cost,adjust_cost,
    cost_replicate,plus_cost,minus_cost,hA,hB,← e]
  by_cases hi : i ∈ P <;> simp [vector,hi] <;> ring

theorem sufficient (hn : n ≤ b) (hb : 0 < b)
    (hA : #P = A+1) (hB : #Pᶜ = B+1) (h : Price A B r s k) : Supplies b P r s k := by
  obtain ⟨x,y,e,hx,hy⟩ := h
  refine ⟨recipe P A B x y,List.replicate s (vector P),recipe_light hn hb _ _ _ _ _,
    vector_light P s, by simp,?_,recipe_sum hA hB e⟩
  rw [List.length_replicate,recipe_size hA hB e]
  rw [Nat.mul_assoc] at hx hy
  omega

theorem exact_supply (hn : 2 ≤ n) (hb : n ≤ b) (hc : 2*b < cut n)
    (hA : #P = A+1) (hB : #Pᶜ = B+1) (hs : s ≤ r) :
    Supplies b P r s k ↔ Price A B r s k :=
  ⟨necessary hc hn hs hA hB,sufficient hb (by omega) hA hB⟩

theorem balanced_price (hs : s ≤ r) :
    Price A A r s k ↔ r + 2*A*((r-s+1)/2) ≤ k := by
  constructor
  · rintro ⟨p,q,e,hp,hq⟩
    rcases le_total p q with h|h
    · exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show (r-s+1)/2 ≤ q by omega)) _).trans hq
    · exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show (r-s+1)/2 ≤ p by omega)) _).trans hp
  · intro h
    refine ⟨(r-s+1)/2,(r-s)/2,by omega,h,?_⟩
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (show (r-s)/2 ≤ (r-s+1)/2 by omega)) _).trans h

theorem balanced_supply (hn : 2 ≤ n) (hb : n ≤ b) (hc : 2*b < cut n)
    (hA : #P = A+1) (hB : #Pᶜ = A+1) (hs : s ≤ r) :
    Supplies b P r s k ↔ r + 2*A*((r-s+1)/2) ≤ k :=
  (exact_supply hn hb hc hA hB hs).trans (balanced_price hs)

theorem single_price :
    Price A B 1 0 k ↔ 1 + 2*min A B ≤ k := by
  constructor
  · rintro ⟨x,y,he,hx,hy⟩
    rcases (show x = 1 ∨ y = 1 by omega) with h|h
    · rw [h,mul_one] at hx
      omega
    · rw [h,mul_one] at hy
      omega
  · intro h
    rcases le_total A B with hl|hl
    · exact ⟨1,0,rfl,by rw [mul_one];omega,by rw [mul_zero];omega⟩
    · exact ⟨0,1,rfl,by rw [mul_zero];omega,by rw [mul_one];omega⟩

theorem first_supply (hn : 2 ≤ n) (hb : n ≤ b) (hc : 2*b < cut n)
    (hA : #P = A+1) (hB : #Pᶜ = B+1) :
    Supplies b P 1 0 k ↔ 1 + 2*min A B ≤ k :=
  (exact_supply hn hb hc hA hB (Nat.zero_le _)).trans single_price

end SymCost
