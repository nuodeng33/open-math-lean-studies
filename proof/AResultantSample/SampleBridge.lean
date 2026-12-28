module

public import AResultantSample.SampleAlgebra
public import AResultantSample.SampleCertificate
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

/-! Concrete rational witness, valid over any field of characteristic zero.
Draft; compile/axioms/replay still required. -/
@[expose] public section
namespace MultiplicationBudget.AResultant.SampleBridge
open Polynomial Matrix SampleCertificate SampleAlgebra
noncomputable section
open scoped Classical

variable (K : Type*) [Field K] [CharZero K]

/-- With S14=S13=S11=1, all other free S/R zero, κ=2,a=b=0.
The link to AQuadric.Input is separate from this abstract sample. -/
def sample : Pencil K where
  c := C (1/2 : K) * c0 X
  a₀ := -(C (1/2 : K)*X^4)-6*X^2
  a₁ := X^3+6*X
  a₂ := 2*X
  b := X^3+6*X
  J := -2*X^2-8
  κ := 2
  axis := -2
  mixed := -2

def F : K[X][X] := ofFn 7 ![f0 X,f1 X,f2 X,f3 X,f4 X,f5 X,f6 X]
def G : K[X][X] := ofFn 6 ![g0 X,g1 X,g2 X,g3 X,g4 X,g5 X]
def V : I → K[X] := ![v0 X,v1 X,v2 X,v3 X,v4 X,v5 X,v6 X,v7 X,v8 X,v9 X,v10 X]
def W : I → K[X] := ![w0 X,w1 X,w2 X,w3 X,w4 X,w5 X,w6 X,w7 X,w8 X,w9 X,w10 X]

theorem half_scale : (2 : K[X])*C (1/2 : K) = 1 := by
  calc
    (2 : K[X])*C (1/2 : K) = C ((2:K)*(1/2)) := by rw [C_mul,C_ofNat]
    _ = 1 := by norm_num

theorem c_twice : 2*(sample K).c = c0 X := by
  change 2*(C (1/2:K)*c0 X) = c0 X
  rw [←mul_assoc,half_scale,one_mul]

theorem a0_twice : 2*(sample K).a₀ = -(X:K[X])^4-12*X^2 := by
  change 2*(-(C (1/2:K)*X^4)-6*X^2) = -(X:K[X])^4-12*X^2
  calc
    _ = -(2*C (1/2:K))*X^4-12*X^2 := by ring
    _ = _ := by rw [half_scale]; ring

theorem c_derivative : (sample K).c.derivative = X := by
  change derivative (C (1/2:K)*c0 X) = X
  have h : derivative (c0 (X:K[X])) = 2*X := by norm_num [c0,C_ofNat]
  rw [derivative_C_mul,h,←mul_assoc,mul_comm (C (1/2:K)) 2,half_scale,one_mul]

theorem bounds : (sample K).Bounds := by
  constructor <;> dsimp [sample,c0] <;> compute_degree!

theorem c_coprime : IsCoprime (sample K).c (sample K).c.derivative := by
  refine ⟨1,-(C (1/2:K)*X),?_⟩
  rw [c_derivative,one_mul]
  change C (1/2:K)*c0 X+(-(C (1/2:K)*X))*X = 1
  calc
    _ = 2*C (1/2:K) := by unfold c0; ring
    _ = 1 := half_scale K

theorem f_scaled : F K = C (4:K[X])*(sample K).f := by
  classical
  ext : 1
  apply DFunLike.ext
  intro i
  by_cases hi : i < 7
  · rw [coeff_C_mul,F,ofFn_coeff_eq_val_of_lt _ hi,(sample K).coeff_f i (by omega)]
    interval_cases i
    · change f0 X = 4*(-C (2:K)*(sample K).c^3)
      rw [show f0 (X:K[X]) = -(c0 X)^3 by unfold f0 c0;ring,←c_twice K,C_ofNat]
      ring
    · simp [f1]
    · change f2 X = 4*(-(sample K).c*(X^3+6*X))
      rw [show f2 (X:K[X]) = -2*c0 X*(X^3+6*X) by unfold f2 c0;ring,←c_twice K]
      ring
    · simp [f3]
    · change f4 X = 4*((sample K).a₁+C (-2:K)*(sample K).c)
      rw [show f4 (X:K[X]) = 4*(X^3+6*X-c0 X) by unfold f4 c0;ring,←c_twice K,C_neg,C_ofNat]
      change 4*(X^3+6*X-2*(sample K).c) = 4*((X^3+6*X)+ -2*(sample K).c)
      ring
    · norm_num [f5,sample]
      ring
    · norm_num [f6,sample,C_ofNat]
  · rw [F,ofFn_coeff_eq_zero_of_ge _ (by omega),coeff_C_mul,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (sample K).f_le (by omega)),mul_zero]

theorem g_scaled : G K = C (2:K[X])*(sample K).g := by
  classical
  ext : 1
  apply DFunLike.ext
  intro i
  by_cases hi : i < 6
  · rw [coeff_C_mul,G,ofFn_coeff_eq_val_of_lt _ hi,(sample K).coeff_g i (by omega)]
    interval_cases i
    · change g0 X = 2*(C (2:K)*(sample K).c^2*(sample K).c.derivative)
      rw [show g0 (X:K[X]) = (c0 X)^2*X by unfold g0 c0;ring,←c_twice K,c_derivative,C_ofNat]
      ring
    · simp [g1]
    · change g2 X = 2*((sample K).c*(sample K).b).derivative
      have he : 2*((sample K).c*(sample K).b) = c0 X*(X^3+6*X) := by
        rw [←mul_assoc,c_twice]
        rfl
      rw [← C_ofNat (R:=K) 2,← derivative_C_mul,C_ofNat,he]
      simp [g2,c0,derivative_mul]
      simp only [C_ofNat]
      ring
    · change g3 X = 2*((sample K).a₀+(sample K).J*(sample K).c).derivative
      have he : 2*((sample K).a₀+(sample K).J*(sample K).c) = -(X:K[X])^4-12*X^2+(-2*X^2-8)*c0 X := by
        calc
          _ = 2*(sample K).a₀+(sample K).J*(2*(sample K).c) := by ring
          _ = _ := by rw [a0_twice,c_twice];rfl
      rw [← C_ofNat (R:=K) 2,← derivative_C_mul,C_ofNat,he]
      simp [g3,c0,derivative_mul]
      simp only [C_ofNat]
      ring
    · change g4 X = 2*((sample K).a₁+C (-2:K)*(sample K).c).derivative
      have he : 2*((sample K).a₁+C (-2:K)*(sample K).c) = 2*(X^3+6*X)-2*c0 X := by
        rw [mul_add,show 2*(C (-2:K)*(sample K).c) = C (-2:K)*(2*(sample K).c) by ring,c_twice,C_neg,C_ofNat]
        change 2*(X^3+6*X)+ -2*c0 X = 2*(X^3+6*X)-2*c0 X
        ring
      rw [← C_ofNat (R:=K) 2,← derivative_C_mul,C_ofNat,he]
      simp [g4,c0,derivative_mul]
      simp only [C_ofNat]
      ring
    · norm_num [g5,sample,derivative_mul]
  · rw [G,ofFn_coeff_eq_zero_of_ge _ (by omega),coeff_C_mul,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (sample K).g_le (by omega)),mul_zero]

omit [CharZero K] in
/-- Each row equality reduces to the corresponding universal integer identity. -/
theorem matrix_certificate (i : I) : combination (rows (F K) (G K)) (V K) i = H X * W K i := by
  induction i using Fin.addCases with
  | left i =>
    simp_rw [combination,rows_left]
    fin_cases i
    · simpa [F,V,W,Fin.sum_univ_succ,smul_eq_mul,f1,f3,mul_comm,add_assoc] using row0 (X:K[X])
    · simpa [F,V,W,Fin.sum_univ_succ,smul_eq_mul,f1,f3,mul_comm,add_assoc] using row1 (X:K[X])
    · simpa [F,V,W,Fin.sum_univ_succ,smul_eq_mul,f1,f3,mul_comm,add_assoc] using row2 (X:K[X])
    · simpa [F,V,W,Fin.sum_univ_succ,smul_eq_mul,f1,f3,mul_comm,add_assoc] using row3 (X:K[X])
    · simpa [F,V,W,Fin.sum_univ_succ,smul_eq_mul,f1,f3,mul_comm,add_assoc] using row4 (X:K[X])
  | right i =>
    simp_rw [combination,rows_right]
    fin_cases i
    · simpa [G,V,W,Fin.sum_univ_succ,smul_eq_mul,g1,mul_comm,add_assoc] using row5 (X:K[X])
    · simpa [G,V,W,Fin.sum_univ_succ,smul_eq_mul,g1,mul_comm,add_assoc] using row6 (X:K[X])
    · simpa [G,V,W,Fin.sum_univ_succ,smul_eq_mul,g1,mul_comm,add_assoc] using row7 (X:K[X])
    · simpa [G,V,W,Fin.sum_univ_succ,smul_eq_mul,g1,mul_comm,add_assoc] using row8 (X:K[X])
    · simpa [G,V,W,Fin.sum_univ_succ,smul_eq_mul,g1,mul_comm,add_assoc] using row9 (X:K[X])
    · simpa [G,V,W,Fin.sum_univ_succ,smul_eq_mul,g1,mul_comm,add_assoc] using row10 (X:K[X])

theorem H_dvd_scaled_res : H (X:K[X]) ∣ resultant (F K) (G K) 6 5 := by
  rw [←det_rows]
  apply determinant_dvd_of_unit_column _ _ (V K) 0
  · change IsUnit (v0 (X:K[X]))
    unfold v0
    simpa [C_ofNat] using (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (15971820125338141766278704671632996746348223307646878012014592 : K) ≠ 0)))
  · intro i
    exact ⟨W K i,matrix_certificate K i⟩

theorem scale_res : resultant (F K) (G K) 6 5 = (4^5*2^6 : K[X]) * (sample K).res := by
  rw [f_scaled K,g_scaled K,resultant_C_mul_left,resultant_C_mul_right,Pencil.res]
  ring

theorem H_dvd_res : H (X:K[X]) ∣ (sample K).res := by
  have h := H_dvd_scaled_res K
  rw [scale_res] at h
  have hu : IsUnit (4^5*2^6 : K[X]) := by
    rw [← C_ofNat (R:=K) 4,← C_ofNat (R:=K) 2,← C_pow,← C_pow,← C_mul]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  exact hu.dvd_mul_left.mp h

omit [CharZero K] in
/-- Actual coefficient specialization at ℓ=0: no resultant degree-padding loophole. -/
theorem F_at_zero : (F K).map (evalRingHom 0) = fAt0 (X:K[X]) := by
  classical
  ext i
  by_cases hi : i < 7
  · rw [coeff_map,F,ofFn_coeff_eq_val_of_lt _ hi]
    interval_cases i <;> norm_num [fAt0,f0,f1,f2,f3,f4,f5,f6,coeff_add,coeff_C_mul,coeff_X_pow,coeff_mul]
  · have h : (fAt0 (X:K[X])).natDegree ≤ 6 := by unfold fAt0;compute_degree!
    rw [coeff_map,F,ofFn_coeff_eq_zero_of_ge _ (by omega),map_zero,coeff_eq_zero_of_natDegree_lt (by omega : (fAt0 (X:K[X])).natDegree < i)]

omit [CharZero K] in
theorem G_at_zero : (G K).map (evalRingHom 0) = gAt0 (X:K[X]) := by
  classical
  ext i
  by_cases hi : i < 6
  · rw [coeff_map,G,ofFn_coeff_eq_val_of_lt _ hi]
    interval_cases i <;> norm_num [gAt0,g0,g1,g2,g3,g4,g5,coeff_add,coeff_C_mul,coeff_X_pow,coeff_mul]
  · have h : (gAt0 (X:K[X])).natDegree ≤ 5 := by unfold gAt0;compute_degree!
    rw [coeff_map,G,ofFn_coeff_eq_zero_of_ge _ (by omega),map_zero,coeff_eq_zero_of_natDegree_lt (by omega : (gAt0 (X:K[X])).natDegree < i)]

theorem res_ne : (sample K).res ≠ 0 := by
  intro hz
  have he : resultant (F K) (G K) 6 5 = 0 := by rw [scale_res,hz,mul_zero]
  have hf : (fAt0 (X:K[X])).natDegree = 6 := by unfold fAt0;compute_degree!
  have hg : (gAt0 (X:K[X])).natDegree = 5 := by unfold gAt0;compute_degree!
  have hc := coprime_of_constant_identity _ _ _ _ (4016:K) (by norm_num) (by simpa only [C_ofNat] using xyBezout (X:K[X]))
  have h0 : resultant (fAt0 (X:K[X])) (gAt0 (X:K[X])) 6 5 = 0 := by
    rw [←F_at_zero K,←G_at_zero K,resultant_map_map,he,map_zero]
  rw [←hf,←hg] at h0
  exact resultant_ne_zero _ _ hc h0

theorem H_degree : (H (X:K[X])).natDegree = 22 := by unfold H;compute_degree!

omit [CharZero K] in
theorem H_derivative : (H (X:K[X])).derivative = Hprime X := by
  unfold H Hprime
  simp [derivative_mul]
  simp only [C_ofNat]
  ring

theorem H_coprime_c : IsCoprime (H (X:K[X])) (sample K).c := by
  have he := hcBezout (X:K[X])
  rw [← c_twice K] at he
  refine coprime_of_constant_identity (hcA (X:K[X])) (hcB X*2) _ _ (3760193536:K) (by norm_num) ?_
  rw [mul_assoc]
  simpa only [C_ofNat] using he

theorem H_separable : Separable (H (X:K[X])) := by
  change IsCoprime (H (X:K[X])) (H (X:K[X])).derivative
  rw [H_derivative]
  refine coprime_of_constant_identity (hdA (X:K[X])) (hdB X) _ _ (479092065787053562059119930212205649749479852468863199250529471984563891269965585155388212221188921498192350543399640413738910876928198622925437251653453927446148520144340516864:K) (by norm_num) ?_
  simpa only [C_ofNat] using hdBezout (X:K[X])

/-- No genericity or axis assertion is hidden in this result: the explicit Pencil
meets the conditions of the frozen Count theorem. -/
theorem sample_conditions : (sample K).Q.natDegree = 22 ∧ IsCoprime (sample K).Q (sample K).c ∧ (sample K).Q.Separable :=
  quotient_conditions _ (bounds K) (c_coprime K) _ (H_degree K) (H_dvd_res K) (res_ne K) (H_coprime_c K) (H_separable K)

theorem sample_chart22 [IsAlgClosed K] : Nat.card (sample K).chartSolutions = 22 := by
  obtain ⟨hd,hc,hs⟩ := sample_conditions K
  exact (sample K).card_chartSolutions (bounds K) (c_coprime K) (by norm_num [sample]) hc hs hd

end
end MultiplicationBudget.AResultant.SampleBridge
