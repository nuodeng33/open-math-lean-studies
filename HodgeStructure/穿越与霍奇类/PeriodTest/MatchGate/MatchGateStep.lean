import MatchGateUpdate

namespace MatchGate
universe u
variable {ι : Type*} {K R : Type u} [Field K] [CharZero K] [CommRing R]
    [Algebra K R] [Fintype ι]

theorem one_step {A : ι → R} {I : Ideal R}
    (hi : I ≤ Ring.jacobson R) (ha : Ideal.span (Set.range A) = I)
    (hz : ∑ i,A i = 0) {φ B : R} (hφ : φ-1 ∈ I)
    (hb : B=1 ∨ B ∈ I) (hs : SqMod φ B) {l : ι → K}
    (hl : Gate Finset.univ l) (m : ℕ) :
    ∃ r : ι → R, (∀ i,r i-1 ∈ principal B * I^(m+1)) ∧
      (∑ i,r i*A i) = 0 ∧
      SqMod (φ*∏ i,r i) (line l (fun i => r i*A i) * B) := by
  have htwo : IsUnit (2:R) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2:K) ≠ 0 by norm_num)).map (algebraMap K R)
  obtain ⟨h,hh⟩ := isUnit_iff_exists_inv.mp htwo
  obtain ⟨w,hw,hψ,_⟩ := sharpen hi hh hφ hb hs (m+1)
  let J := principal B * I^m
  have heq : principal B * I^(m+1) = J*I := by rw [pow_succ,← mul_assoc]
  rw [heq] at hψ ⊢
  obtain ⟨z,hz',e,he,s,hs',hp⟩ := gate_unit hi Ideal.mul_le_right hψ hl
  let X := fun i => (e i:R)*A i
  have hx : Ideal.span (Set.range X) = I :=
    (span_units (x:=A) (y:=X) (fun i => ⟨_,(e i).isUnit,rfl⟩)).symm.trans ha
  have hX (i) : X i ∈ I := by
    rw [← hx]
    exact Ideal.subset_span ⟨i,rfl⟩
  obtain ⟨u,hu,hu'⟩ := split_span (show z ∈ J*Ideal.span (Set.range X) by rw [hx];exact hz')
  let L := line l X
  refine ⟨fun i => (1-L*u i)*(e i:R),adjusted_close hz' (line_mem hX l) he hu,?_,?_⟩
  · simp only [mul_assoc]
    exact adjusted_sum (linear_sum hz he) hu'
  · have hw' (i) : u i ∈ principal B := Ideal.mul_le_left (hu i)
    have ht := adjusted_square hi hX hw' hw hs' hp (l:=l)
    simpa only [L, X, mul_assoc] using ht

end MatchGate
