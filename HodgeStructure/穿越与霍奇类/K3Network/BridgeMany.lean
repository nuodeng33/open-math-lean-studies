import BridgePair

namespace KSBridge

open IsLocalRing

variable {R ι : Type*} [CommRing R] [IsLocalRing R]

theorem many_pairs (s : Finset ι) (u v t : ι → R)
    (hu : ∀ i, u i ∈ maximalIdeal R) (hv : ∀ i, v i ∈ maximalIdeal R) :
    ∃ l r : ι → R, (∀ i, IsUnit (l i) ∧ IsUnit (r i) ∧
      l i*u i + r i*v i = u i+v i ∧ (u i+v i) ∣ (l i-r i)) ∧
      (∏ i ∈ s, (l i * r i)) =
        (1 + ∑ i ∈ s, t i * (u i + v i)) * (∏ i ∈ s, r i)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1, fun _ => 1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨l, r, hl, he⟩ := ih
    let B := 1 + ∑ j ∈ s, t j * (u j + v j)
    have hb : IsUnit B := by
      apply near_one
      exact (maximalIdeal R).sum_mem fun j _ =>
          (maximalIdeal R).mul_mem_left _ ((maximalIdeal R).add_mem (hu j) (hv j))
    obtain ⟨g, _, hbg⟩ := unit_inverse hb
    obtain ⟨a,b,ha,hb',heq,hprod,hdiv⟩ := one_pair (hu i) (hv i) (t i * g)
    refine ⟨Function.update l i a, Function.update r i b, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst j
        rw [Function.update_self, Function.update_self]
        exact ⟨ha,hb',heq, t i*g*b, hdiv.trans (by ring)⟩
      · simpa only [Function.update_of_ne hji] using hl j
    · rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
        Function.update_self, Function.update_self]
      have H₁ : (∏ j ∈ s, (Function.update l i a j * Function.update r i b j)) =
          ∏ j ∈ s, l j * r j := Finset.prod_congr rfl fun j hj => by
        simp [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
      have H₂ : (∏ j ∈ s, Function.update r i b j) = ∏ j ∈ s, r j :=
        Finset.prod_congr rfl fun j hj =>
          Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
      have H₃ : (1+t i*g*(u i + v i)) * B = B+t i*(u i+v i) := by
        calc
          _ = B + t i*(u i+v i)*(B*g) := by ring
          _ = _ := by rw [hbg,mul_one]
      rw [H₁,H₂,he,hprod]
      calc
        _ = ((1+t i*g*(u i+v i))*B)*(b*∏ j ∈ s, r j)^2 := by dsimp [B]; ring
        _ = _ := by rw [H₃]; dsimp [B]; ring

end KSBridge
