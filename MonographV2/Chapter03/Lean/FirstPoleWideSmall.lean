import FirstPoleWideOriginal
import FirstPoleWideSlots
import FirstPoleError

/-! At the first odd scale in a large quadratic shift, a unit-bounded ratio makes the fifth and corrected third slots strictly smaller. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}
theorem small_combination {Z U a b c d w V p : K}
    (hu : 0<u) (hz : v Z<1) (hx : v U≤1) (ha : v a≤u) (hb : v b≤u)
    (hc : v c≤u) (hd : v d<u) (hw : v w<u) (hv : v V≤1)
    (eq : p+w*V=Z^2*a+Z*b-U*(Z*c+d)) : v p<u := by
  have lt {x y : K} (f : v x<1) (g : v y≤u) : v (x*y)<u := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left g zero_le).trans_lt
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right f hu)
  have sq : v (Z^2)<1 := by
    rw [map_pow,pow_two]
    exact (mul_le_of_le_one_left zero_le hz.le).trans_lt hz
  have m : v (U*(Z*c+d))<u := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hx).trans_lt (v.map_add_lt (lt hz hc) hd)
  have n : v (w*V)<u := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hv).trans_lt hw
  rw [eq_sub_of_add_eq eq]
  exact v.map_sub_lt (v.map_sub_lt (v.map_add_lt (lt sq ha) (lt hz hb)) m) n

theorem small_pair {Z U r h : K} {V W P L R S : K[X]} {i : ℕ}
    (hu : 0<u) (hz : v Z<1) (hx : v U≤1) (hw : Centered W 4)
    (three : v 3=1) (four : v 4=1) (hr : v r≤u) (hw1 : v (W.coeff 1)<u)
    (gv : (parityGrade v u).Good V) (gw : (parityGrade v u).Good W)
    (gr : (parityGrade v u).Good R) (gs : (parityGrade v u).Good S)
    (hi : i=5 ∨ i=3)
    (eq : (L.coeff i-(if i=3 then P.coeff 11 else 0))+W.coeff 1*V.coeff (i-1) =
      Z^2*(cut V i R-3*r*W.coeff (i-1))+Z*(cut V i S-4*r*(if i=3 then 1 else 0))-
      U*(Z*cut V i (W*W)+3*cut V i (axis h*W))) :
    v (L.coeff i-(if i=3 then P.coeff 11 else 0))<u := by
  have odd : i%2=1 := by omega
  have ww : (parityGrade v u).Good (W*W) := (parityGrade v u).good_mul gw gw
  refine small_combination hu hz hx ?_ ?_ ((bounded_cut v u V (W*W) i gv ww).2 odd)
    ?_ hw1 (gv _).1 eq
  · apply v.map_sub_le ((bounded_cut v u V R i gv gr).2 odd)
    rw [map_mul,map_mul,three,one_mul]
    exact (mul_le_of_le_one_right zero_le (gw _).1).trans hr
  · apply v.map_sub_le ((bounded_cut v u V S i gv gs).2 odd)
    rw [map_mul,map_mul,four,one_mul]
    exact (mul_le_of_le_one_right zero_le (by split <;> simp)).trans hr
  rw [map_mul,three,one_mul]
  obtain ⟨_,b,c,_⟩ := axis_slots (V:=V) hw h
  rcases hi with rfl|rfl
  · rwa [b,map_zero]
  rwa [c]

#print axioms small_combination
#print axioms small_pair
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
