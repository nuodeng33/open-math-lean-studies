import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Rank bound in the special fiber of the sixth packet. -/
namespace MF25.ReflectionSixthPacket
open scoped Pointwise
variable {R : Type} [CommRing R] [Algebra ℚ R]
set_option maxHeartbeats 1100000
set_option maxRecDepth 19000

def pForm (e w : R) := 5920*e^2 + 480*e*w + 9*w^2
def qForm (e w : R) := 9200*e^2 + 1120*e*w + 33*w^2

theorem packet_nat_unit (R : Type) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (hn : n ≠ 0) : IsUnit (n:R) := by
  have h : IsUnit (n:ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  simpa only [map_natCast] using h.map (algebraMap ℚ R)

/-- The four cubic multiples span all cubics. This is applied with
the two quadratic forms in m³, allowing arbitrary higher terms. -/
theorem cubic_multiples (I : Ideal R) (e w : R)
    (hep : e*pForm e w ∈ I) (hwp : w*pForm e w ∈ I)
    (heq : e*qForm e w ∈ I) (hwq : w*qForm e w ∈ I) :
    e^3 ∈ I ∧ e^2*w ∈ I ∧ e*w^2 ∈ I ∧ w^3 ∈ I := by
  have h (a b c d : R) : a*(e*pForm e w) + b*(w*pForm e w) +
      c*(e*qForm e w) + d*(w*qForm e w) ∈ I :=
    I.add_mem (I.add_mem (I.add_mem (I.mul_mem_left a hep)
      (I.mul_mem_left b hwp)) (I.mul_mem_left c heq)) (I.mul_mem_left d hwq)
  refine ⟨?_,?_,?_,?_⟩
  · apply (I.unit_mul_mem_iff_mem (packet_nat_unit R 39440 (by decide))).mp
    convert h 1267 88 (-811) (-24) using 1
    unfold pForm qForm
    norm_num
    ring
  · apply (I.unit_mul_mem_iff_mem (packet_nat_unit R 118320 (by decide))).mp
    convert h (-73600) (-5159) 47360 1407 using 1
    unfold pForm qForm
    norm_num
    ring
  · apply (I.unit_mul_mem_iff_mem (packet_nat_unit R 4437 (by decide))).mp
    convert h 53935 3806 (-34706) (-1038) using 1
    unfold pForm qForm
    norm_num
    ring
  · apply (I.unit_mul_mem_iff_mem (packet_nat_unit R 13311 (by decide))).mp
    convert h (-3183200) (-225715) 2048320 61962 using 1
    unfold pForm qForm
    norm_num
    ring

theorem packet_cube_zero (m : Ideal R) (e w : R)
    (hspan : m = Ideal.span {e,w}) (hjac : m ≤ Ring.jacobson R)
    (hp : pForm e w ∈ m^3) (hq : qForm e w ∈ m^3) : m^3 = ⊥ := by
  classical
  have he : e ∈ m := by rw [hspan];exact Ideal.subset_span (by simp)
  have hw : w ∈ m := by rw [hspan];exact Ideal.subset_span (by simp)
  have hf : m.FG := ⟨{e,w},by simpa using hspan.symm⟩
  obtain ⟨h0,h1,h2,h3⟩ := cubic_multiples (m*m^3) e w
    (Ideal.mul_mem_mul he hp) (Ideal.mul_mem_mul hw hp)
    (Ideal.mul_mem_mul he hq) (Ideal.mul_mem_mul hw hq)
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson m _ (Ideal.FG.pow hf) _ hjac
  change m^3 ≤ m*m^3
  conv_lhs => rw [show (3:ℕ)=2+1 by decide,pow_succ,pow_two,hspan,
    Ideal.span_mul_span,Ideal.span_mul_span]
  apply Ideal.span_le.mpr
  rintro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := Set.mem_mul.mp ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc hd hb
  change (c*d)*b ∈ m*m^3
  rcases hc with hc|hc <;> rcases hd with hd|hd <;> rcases hb with hb|hb <;> rw [hc,hd,hb]
  · rw [show e*e*e=e^3 by ring]; exact h0
  · rw [show e*e*w=e^2*w by ring]; exact h1
  · rw [show e*w*e=e^2*w by ring]; exact h1
  · rw [show e*w*w=e*w^2 by ring]; exact h2
  · rw [show w*e*e=e^2*w by ring]; exact h1
  · rw [show w*e*w=e*w^2 by ring]; exact h2
  · rw [show w*w*e=e*w^2 by ring]; exact h2
  · rw [show w*w*w=w^3 by ring]; exact h3

#print axioms cubic_multiples
#print axioms packet_cube_zero
end MF25.ReflectionSixthPacket
