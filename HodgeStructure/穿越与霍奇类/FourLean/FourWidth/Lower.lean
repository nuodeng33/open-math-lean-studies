import FourWidth.Ends

namespace FourWidth
open Finset

variable {I R K D E H : Type*} [Fintype I] [LinearOrder I] [CommRing R] [CommRing K]
    [CommRing D] [IsDomain D] [CommRing E] [IsDomain E] [CommRing H] [IsDomain H]
variable {z : I → R} {π : R →+* D} {res : D →+* K}
variable {π' : R →+* E} {res' : E →+* K} {π'' : R →+* H} {res'' : H →+* K}

omit [LinearOrder I] in
theorem through_span (w : ℕ) (ρ : R →+* K) (hf : ∀ t ∈ Short z w, ∀ i, ρ (t i) = 0)
    (t : I → R) (ht : t ∈ Generated z w) : ∀ i, ρ (t i) = 0 := by
  apply Submodule.span_induction (p := fun x _ => ∀ i, ρ (x i) = 0) _ _ _ _ ht
  · exact hf
  · simp
  · intro x y _ _ hx hy i
    rw [Pi.add_apply, map_add, hx, hy, add_zero]
  intro a x _ hx i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, hx, mul_zero]

theorem two_zero (left : Strict z (· < ·) π res)
    (right : Strict z (· > ·) π' res') (same : ∀ x, res (π x) = res' (π' x))
    (t : I → R) (ht : t ∈ Generated z 2) : ∀ i, res (π (t i)) = 0 := by
  refine through_span 2 (res.comp π) ?_ t ht
  rintro x ⟨hz,S,hcard,hs⟩ i
  by_contra hi
  obtain ⟨hxi,⟨a,ha,hlt⟩,⟨b,hb,hgt⟩⟩ := between left right same hz hs (i := i) hi
  have hh := triple_card ha hxi hb hlt hgt
  omega

theorem three_zero (left : Strict z (· < ·) π res)
    (right : Strict z (· > ·) π' res') (same : ∀ x, res (π x) = res' (π' x))
    {d : H} (hd : d ≠ 0) (hh : ∀ i, π'' (z i) = d)
    (third : ∀ x, res (π x) = res'' (π'' x))
    (t : I → R) (ht : t ∈ Generated z 3) : ∀ i, res (π (t i)) = 0 := by
  refine through_span 3 (res.comp π) ?_ t ht
  rintro x ⟨hz,S,hcard,hs⟩ i
  by_contra hi
  obtain ⟨hxi,⟨a,ha,hlt⟩,⟨b,hb,hgt⟩⟩ := between left right same hz hs (i := i) hi
  have no2 (j : I) (hj : j ≠ i) : res (π (x j)) = 0 := by
    by_contra hj'
    obtain ⟨hxj,⟨c,hc,hlt'⟩,⟨d',hd',hgt'⟩⟩ := between left right same hz hs hj'
    rcases hj.lt_or_gt with h | h
    · have he := quad_card hc hxj hxi hb hlt' h hgt
      omega
    have he := quad_card ha hxi hxj hd' hlt h hgt'
    omega
  have hsum : ∑ j, res (π (x j)) = 0 := by
    simp only [third]
    exact commons hd hh res'' hz
  rw [Finset.sum_eq_single i (fun j _ hj => no2 j hj) (by simp)] at hsum
  exact hi hsum

end FourWidth
