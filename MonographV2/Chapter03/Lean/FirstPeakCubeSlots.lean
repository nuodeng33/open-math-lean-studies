import FirstPeakWide

/-! The cubic layer at all four low indices, including the zero coefficient at seven. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
open SecondPole
variable {K : Type} [Field K]

theorem square_slots {W : K[X]} (hw : Centered W 4) :
    (W*W).coeff 8=1 ∧ (W*W).coeff 7=0 ∧ (W*W).coeff 6=2*W.coeff 2 ∧
    (W*W).coeff 5=2*W.coeff 1 ∧ (W*W).coeff 3=2*W.coeff 2*W.coeff 1 := by
  have c (i : ℕ) (hi : i≤8) := coeff_window hw.degree.le hw.degree.le i hi
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  rw [c 8 (by decide),c 7 (by decide),c 6 (by decide),c 5 (by decide),c 3 (by decide)]
  norm_num [divWindow,hw.top,w3]
  repeat' apply And.intro
  all_goals ring

theorem cube_slots {V W : K[X]} (hv : Centered V 8) (hw : Centered W 4) (t s r : K) :
    let p := cube W t s r
    let k := W.coeff 2
    let l := W.coeff 1
    cut V 7 p=0 ∧
    cut V 6 p=t^2*(3*s-t*(V.coeff 6-2*k)) ∧
    cut V 5 p=t^2*(3*r-t*(V.coeff 5-2*l)) ∧
    cut V 3 p=t^3*(2*k*l-V.coeff 3)+3*t^2*(s*l+r*k)+4*t*s*r := by
  obtain ⟨a,b,c,d,e⟩ := square_slots hw
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  have v7 : V.coeff 7=0 := hv.prev (by decide)
  have w5 : W.coeff 5=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have w6 : W.coeff 6=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have w7 : W.coeff 7=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have b0 : (B s r).natDegree≤2 := by unfold B;compute_degree!
  have e0 : (E W t s r).natDegree≤4 :=
    bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le) (b0.trans (by decide))
  have e3 : (E W t s r).coeff 3=0 := by
    rw [E,coeff_add,coeff_C_mul,w3,coeff_eq_zero_above b0 (by decide)]
    ring
  have bb : B s r*B s r=C (s^2)*X^4+C (2*s*r)*X^3+C (r^2)*X^2 := by
    simp only [B,map_pow,map_mul,map_ofNat]
    ring
  have wb : W*B s r=C s*(X^2*W)+C r*(X^1*W) := by unfold B;ring
  dsimp only
  simp only [cut,cube,wb,bb,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X_pow_mul',
    a,b,c,d,e,e3,coeff_eq_zero_above e0 (by decide : 4<5),
    coeff_eq_zero_above e0 (by decide : 4<6),coeff_eq_zero_above e0 (by decide : 4<7),
    coeff_eq_zero_above e0 (by decide : 4<8)]
  norm_num [w3,w5,w6,w7,hw.top,v7]
  repeat' apply And.intro
  all_goals ring

#print axioms square_slots
#print axioms cube_slots
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
