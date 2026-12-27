import SecondFiniteConstantProgram
import SecondFiniteConstantPair
import SecondOriginalShiftRows
import SecondActualRecoverNatural

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1000000
variable {R S:Type} [CommRing R] [Nontrivial R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Exact physical high remainder scalar-map compatibility, by actual
centered monic division and the actual section maps. -/
theorem finiteSecS_map (φ:R→+*S) {Y:R[X]} (hy:Centered Y 32) (w:RowInput R):
    (secS Y w).map φ=secS (Y.map φ) (mapRowInput φ w):=by
  exact second_secS_map φ hy w

/-- The true paired low/high polynomial used in all three original
constant-pole comparison charts. The first three selected coefficients
are unpaired because the original high remainder has degree below eight. -/
def finiteConstantPaired (Y:R[X]) (w:RowInput R) (δ:R):R[X]:=
  let z:RowInput R:={w with c:=0}
  let e:=z.x*hOf Y (sectionT Y {z with x:=0})
  finiteConstantProgram Y z e δ+secS Y z

/-- Every selected high coefficient is independent of the physical c.
This is the literal original high displacement identity. -/
theorem finiteSecS_selected_c_zero {Y:R[X]} (hy:Centered Y 32) (w:RowInput R)
    (j:ℕ) (hj:4<j∨j=3):
    (secS Y {w with c:=0}).coeff j=(secS Y w).coeff j:=by
  let z:RowInput R:={w with c:=0}
  have H:=actual_second_shift_high_slopes hy w
  have Z:=actual_second_shift_high_slopes hy z
  rcases hj with hh|rfl
  · by_cases h8:8≤j
    · rw [coeff_eq_zero_of_natDegree_lt ((secS_bound hy z).trans_le h8),coeff_eq_zero_of_natDegree_lt ((secS_bound hy w).trans_le h8)]
    · have hc:j=5∨j=6∨j=7:=by omega
      rcases hc with rfl|rfl|rfl
      · exact Z.2.2.1.trans H.2.2.1.symm
      · exact Z.2.1.trans H.2.1.symm
      · exact Z.1.trans H.1.symm
  · exact Z.2.2.2.trans H.2.2.2.symm

/-- At a genuine original point with c pole inverse δ, every one of the
seven paired equations vanishes exactly before taking any residues. -/
theorem finiteConstantPaired_actual {Y:R[X]} (hy:Centered Y 32) (w:RowInput R)
    (δ:R) (hδ:δ*w.c=1) (j:ℕ) (hj:4<j∨j=3)
    (hlo:(secRsub Y w).coeff j=0) (hhi:(secS Y w).coeff j=0):
    (finiteConstantPaired Y w δ).coeff j=0:=by
  unfold finiteConstantPaired
  rw [coeff_add,finiteSecS_selected_c_zero hy w j hj,hhi,add_zero]
  have H:=finiteConstantProgram_actual hy w δ hδ j hj hlo
  exact H

/-- The crucial exact original base cancellation, before any direction
residue and without an asymptotic assumption on the other coordinates. -/
theorem finiteConstantPaired_base {Y:R[X]} (hy:Centered Y 32) (w:RowInput R)
    (hx:w.x=0) (hu:w.u=2*w.t) (hs:w.s=0) (hr:w.r=0) (j:ℕ) (hj:4<j∨j=3):
    (finiteConstantPaired Y w 0).coeff j=0:=by
  let z:RowInput R:={w with c:=0}
  let e:=z.x*hOf Y (sectionT Y {z with x:=0})
  have he:e=0:=by unfold e;change w.x*_=0;rw [hx,zero_mul]
  have A:=second_finite_constant_pair_affine hy z hx hu hs hr rfl 1 j hj
  have h0:(finiteLowProgram Y z e).coeff j=(secRsub Y z).coeff j:=finiteLowProgram_actual hy z j hj
  have h1:(finiteLowProgram Y {z with c:=1} e).coeff j=(secRsub Y {z with c:=1}).coeff j:=finiteLowProgram_actual hy {z with c:=1} j hj
  unfold finiteConstantPaired finiteConstantProgram finiteLowSlope
  simp only [map_zero,zero_mul,zero_add,coeff_add,coeff_sub]
  change (finiteLowProgram Y {z with c:=1} e).coeff j-(finiteLowProgram Y z e).coeff j+(secS Y z).coeff j=0
  rw [h0,h1,A,one_mul]
  ring

/-- Exact naturality of the entire paired polynomial, not merely of its
truncated approximation. -/
theorem finiteConstantPaired_map (φ:R→+*S) {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) (δ:R):
    (finiteConstantPaired Y w δ).map φ=finiteConstantPaired (Y.map φ) (mapRowInput φ w) (φ δ):=by
  unfold finiteConstantPaired
  simp only [Polynomial.map_add,finiteConstantProgram_map φ hy,finiteSecS_map φ hy,map_mul,
    actual_h_map φ hy (section_center _ _),actual_section_map φ hy,mapRowInput,map_zero]

#print axioms finiteSecS_map
#print axioms finiteSecS_selected_c_zero
#print axioms finiteConstantPaired_actual
#print axioms finiteConstantPaired_base
#print axioms finiteConstantPaired_map
end
end MultiplicationBudget.BRowBridge
