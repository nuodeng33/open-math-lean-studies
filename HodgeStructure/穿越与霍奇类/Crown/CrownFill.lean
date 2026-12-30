import CrestCollide

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {h p r : ℕ} {F : Type*} [Field F] {x : F} {S : Finset ℕ}

theorem fill_orders (hh : 0 < h) (hr : below h r) (hs : S ⊆ signs h)
    (hc : S.card = r+1) (hp : p.Prime) (ho : p ≠ 2) [CharP F p]
    (hx : ∀ i ∈ S, IsRoot (cyclotomic i F) x) :
    ∀ b ≤ r, p^b * orderOf x ∈ S := by
  have he : ∀ i ∈ S, i = p ^ i.factorization p * orderOf x :=
    fun i hi => order_positive hp (positive_order (hs hi)) (hx _ hi)
  have ha : Set.MapsTo (fun i : ℕ => i.factorization p) S (range (r+1)) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (odd_index hh hr hp ho (hs hi)))
  have hb : Set.InjOn (fun i : ℕ => i.factorization p) S := by
    intro i hi j hj heq
    change i.factorization p = j.factorization p at heq
    exact (he i hi).trans (by rw [heq]; exact (he j hj).symm)
  have hg := Finset.surjOn_of_injOn_of_card_le _ ha hb (by rw [hc,card_range])
  intro b hbr
  obtain ⟨i,hi,rfl⟩ := hg (show b ∈ range (r+1) from mem_range.mpr (Nat.lt_succ_of_le hbr))
  change p ^ i.factorization p * orderOf x ∈ S
  rwa [←he i hi]

theorem two_few (hh : 0 < h) (hs : S ⊆ signs h)
    [CharP F 2] (hx : ∀ i ∈ S, IsRoot (cyclotomic i F) x) : S.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have hi' := order_positive Nat.prime_two (positive_order (hs hi)) (hx i hi)
  have hj' := order_positive Nat.prime_two (positive_order (hs hj)) (hx j hj)
  rw [two_exact hh (hs hi)] at hi'
  rw [two_exact hh (hs hj)] at hj'
  exact hi'.trans hj'.symm

theorem all_orders (hh : 0 < h) (hr : below h r) (hs : S ⊆ signs h)
    (hc : S.card = r+1) (hn : 0 < r) (hx : ∀ i ∈ S, IsRoot (cyclotomic i F) x) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∃ j : ℕ, ∀ b ≤ r, p^b * j ∈ S := by
  obtain ⟨p,hp⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with h|rfl
  · by_cases h2 : p = 2
    · subst p
      have := two_few hh hs hx
      omega
    exact ⟨p,h,h2,orderOf x,fill_orders hh hr hs hc h h2 hx⟩
  · let _ := CharP.charP_to_charZero F
    have hz : S.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      (order_zero (positive_order (hs hi)) (hx i hi)).trans
        (order_zero (positive_order (hs hj)) (hx j hj)).symm
    omega

end
end LocalArity
