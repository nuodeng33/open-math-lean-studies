import CrestOrder

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {h p r : ℕ} {F : Type*} [Field F] {x : F}
  {S : Finset ℕ}

def below (h r : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → h.factorization p ≤ r

theorem odd_index (hh : 0 < h) (hr : below h r) (hp : p.Prime)
    (ho : p ≠ 2) {n : ℕ} (hn : n ∈ signs h) : n.factorization p ≤ r := by
  have hw := ((Nat.factorization_le_iff_dvd (positive_order hn).ne'
    (show 2*h ≠ 0 by omega)).mpr ((signs_iff hh).mp hn).1) p
  rw [Nat.factorization_mul (by decide) hh.ne',add_apply,
    Nat.Prime.factorization Nat.prime_two,Finsupp.single_eq_of_ne ho,zero_add] at hw
  exact hw.trans (hr p hp ho)

theorem collision_positive (hh : 0 < h) (hr : below h r) (hs : S ⊆ signs h)
    (hp : p.Prime) [CharP F p] (hx : ∀ i ∈ S, IsRoot (cyclotomic i F) x) :
    S.card ≤ r+1 := by
  have he : ∀ i ∈ S, i = p ^ i.factorization p * orderOf x :=
    fun i hi => order_positive hp (positive_order (hs hi)) (hx _ hi)
  by_cases h2 : p = 2
  · subst p
    apply le_trans _ (show 1 ≤ r + 1 by omega)
    apply card_le_one.mpr
    intro i hi j hj
    have hi' := he i hi
    have hj' := he j hj
    rw [two_exact hh (hs hi)] at hi'
    rw [two_exact hh (hs hj)] at hj'
    exact hi'.trans hj'.symm
  rw [←card_range (r+1)]
  apply card_le_card_of_injOn (fun i : ℕ => i.factorization p)
  · exact fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (odd_index hh hr hp h2 (hs hi)))
  · intro i hi j hj hij
    change i.factorization p = j.factorization p at hij
    exact (he i hi).trans (by rw [hij]; exact (he j hj).symm)

theorem collision (hh : 0 < h) (hr : below h r) (hs : S ⊆ signs h)
    (hx : ∀ i ∈ S, IsRoot (cyclotomic i F) x) : S.card ≤ r+1 := by
  obtain ⟨p,hp⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hp'|rfl
  · exact collision_positive hh hr hs hp' hx
  · have := CharP.charP_to_charZero F
    apply le_trans _ (show 1 ≤ r + 1 by omega)
    exact card_le_one.mpr fun i hi j hj =>
      (order_zero (positive_order (hs hi)) (hx i hi)).trans
        (order_zero (positive_order (hs hj)) (hx j hj)).symm

theorem collide_max (hh : 0 < h) (hr : below h r) (hs : S ⊆ signs h)
    {M : Ideal ℤ[X]} (hM : M.IsMaximal) (hc : ∀ j ∈ S, cyclotomic j ℤ ∈ M) :
    S.card ≤ r+1 := by
  let _ := Ideal.Quotient.field M
  let f := Ideal.Quotient.mk M
  exact collision hh hr hs (x := f X) fun i hi =>
    (root_int f i).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hc _ hi))

end
end LocalArity
