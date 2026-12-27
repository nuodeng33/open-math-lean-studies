import FirstPeakSixMixedLift
import FirstPeakSixStrip

/-! Leading constraints over the same dual number ring when c has a pole. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _
local notation "o" => line K
local notation "j" => embed K
variable {mode : Bool} {u a p : K} {w : RowInput K}

theorem mixed_interpret (h : mixLimit mode u w a p) (ha : w.a=0) (hc : w.c=0) :
    (∀ i : Fin 11, i.val<4 → piece mode (chartTarget u) (chartInput w) (j a) (o*j p) i=0) ∧
    Mixed (chart u w p) (chart u (chosen w 1) p) 0 := by
  have y : j ∘ single u=single (j u) := by
    funext k
    by_cases eq29 : k.val=29 <;> simp [single,eq29]
  have b : vary (dirInput w) o=chartInput w := by
    simp [vary,chartInput,dirInput,embed,mapInput,ha,rat]
  have r : ∀ i, crossing mode (chartTarget u) (chartInput w) (j a) (o*j p) 0 i=0 := by
    intro i
    have t := h i
    change mixedFamily mode (j ∘ single u) (dirInput w) (j a) (j p) 0 o i=0 at t
    rw [mixedFamily,y,square_label,b] at t
    exact t
  rw [crossing_iff] at r
  have z : chosen (chartInput w) 0=chartInput w := by simp [chosen,chartInput,hc]
  have l : chosen (chartInput w) 1=chartInput (chosen w 1) := by simp [chosen,chartInput]
  rw [z,l] at r
  exact r

theorem mixed_regular (h : mixLimit false u w a p) (ha : w.a=0) (hc : w.c=0)
    (hf : w.f≠0) :
    p=0 ∧ w.g=0 ∧ Mixed (chart u w 0) (chart u (chosen w 1) 0) 0 := by
  obtain ⟨rows,mixed⟩ := mixed_interpret h ha hc
  let d := chart u w p
  have e0 : (1-j a)*(d.J-0*d.N)-(d.J-1*d.N)=0 := rows 0 (by decide)
  have e1 : (1-j a)*(d.H-0*(o*j p))-(d.H-1*(o*j p))=0 := rows 1 (by decide)
  have h0 : d.H=0 := (lead u w p).1
  have h1 : 2*d.J= -(o*j p) := (lead u w p).2.1
  have h2 : 3*d.N= -2*j w.f*(o*j w.g) := (lead u w p).2.2
  rw [h0] at e1
  have p0 : p=0 := by apply detect;linear_combination e1
  rw [p0,map_zero,mul_zero,neg_zero] at h1
  have g : 4*w.f*w.g=0 := by
    apply detect
    rw [map_mul,map_mul,map_ofNat]
    linear_combination 2*h2-6*e0-3*(j a)*h1
  have g0 := (mul_eq_zero.mp g).resolve_left (mul_ne_zero (by norm_num) hf)
  subst p
  exact ⟨rfl,g0,mixed⟩

theorem mixed_polar (h : mixLimit true u w 0 p) (ha : w.a=0) (hc : w.c=0)
    (hf : w.f≠0) :
    p=0 ∧ w.b=(3/8)*u ∧ Mixed (chart u w 0) (chart u (chosen w 1) 0) 0 := by
  obtain ⟨rows,mixed⟩ := mixed_interpret h ha hc
  rw [map_zero] at rows
  let d := chart u w p
  have e0 : d.J-0*d.N=0 := rows 0 (by decide)
  have e2 : d.F*d.rev 0 5-d.G*d.rev 0 6=0 := rows 2 (by decide)
  rw [zero_mul,sub_zero] at e0
  have l : 2*d.J= -(o*j p) := (lead u w p).2.1
  have p0 : p=0 := by apply detect;linear_combination l-2*e0
  have top : Centered (chartTarget u) 32 := by
    rw [chartTarget,←square_label]
    exact NormalB.target_top _
  obtain ⟨q,r⟩ := reversed top (chartInput w) (o*j p)
  change d.rev 0 6=_ at q
  change d.rev 0 5=_ at r
  have e29 : (chartTarget u).coeff 29=o*j u := by
    rw [chartTarget,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X_pow]
    norm_num
  have e30 : (chartTarget u).coeff 30=0 := by
    rw [chartTarget,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X_pow]
    norm_num
  rw [r,q,e29,e30] at e2
  change j w.f*(3*(o*j u)-8*(o*j w.b))-(o*j w.g)*(3*0-8*0)=0 at e2
  have b : w.f*(3*u-8*w.b)=0 := by
    apply detect
    rw [map_mul,map_sub,map_mul,map_mul,map_ofNat,map_ofNat]
    linear_combination e2
  have v := (mul_eq_zero.mp b).resolve_left hf
  subst p
  exact ⟨rfl,by linear_combination -v/8,mixed⟩


#print axioms mixed_interpret
#print axioms mixed_regular
#print axioms mixed_polar
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

