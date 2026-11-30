import MatrixCertificates.Degree32BBranchArithmetic
import MatrixCertificates.Degree32BranchCoordinate
import MatrixCertificates.Degree32BGeneric

/-! Two integral points of the centered product20 model give the same
polynomial. At these points the product term has the form `C * D * (D + U)`,
with a shared lower readout, and exchanging the two degree-twelve factors
preserves the output. The degree-eight coefficient of the degree-twelve
register changes from zero to one.

The Jacobians of the 31 evaluations at 0 through 30 are invertible modulo
101 at both points. The inverse function theorem gives two separated
preimages of every nearby centered monic polynomial. Equality at the
evaluation points suffices because the difference has degree at most 30. -/

namespace MultiplicationBudget.TwoRationalBranches
open Polynomial Chart Degree32BGeneric Filter Topology
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

open private MultiplicationBudget.Degree32BGeneric.readout
  MultiplicationBudget.Degree32BGeneric.octic MultiplicationBudget.Degree32BGeneric.twelfth
  MultiplicationBudget.Degree32BGeneric.basis MultiplicationBudget.Degree32BGeneric.lo
  MultiplicationBudget.Degree32BGeneric.prefixPoint
  MultiplicationBudget.Degree32BGeneric.centeredPoly
  MultiplicationBudget.Degree32BGeneric.centeredPoly_data from MatrixCertificates.Degree32BGeneric
open private MultiplicationBudget.Degree32BLinear.Top.mul
  MultiplicationBudget.Degree32BLinear.basis_degree_list
  MultiplicationBudget.Degree32BLinear.pivDegrees
  MultiplicationBudget.Degree32BLinear.linearPart_high from MatrixCertificates.Degree32BLinear
open private MultiplicationBudget.Rank32.lift_det from MatrixCertificates.MultiplicationRank32Model
open private MultiplicationBudget.Chart.surj_of_det_ne from MatrixCertificates.MultiplicationLocal

abbrev V := Fin 31 → ℝ
def center (side : Bool) : V := fun i => point side i
def model (z : V) : ℝ[X] := MultiplicationBudget.Degree32BGeneric.readout z
def samples (z : V) (i : Fin 31) : ℝ := circuit z (fun n => (i.val : ℝ)^n)

private theorem scalar_model (z : V) (x : ℝ) :
    (model z).eval x = circuit z (fun n => x^n) := by
  have list : List.ofFn (fun i : Fin 14 => z (Fin.natAdd 17 i)) =
    [z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 28,z 29,z 30] := rfl
  simp only [model,MultiplicationBudget.Degree32BGeneric.readout,list,MultiplicationBudget.Degree32BGeneric.basis,Normal.linearPart,
    smul_eq_C_mul,eval_add,eval_mul,eval_C,eval_pow,eval_X,
    MultiplicationBudget.Degree32BGeneric.octic,MultiplicationBudget.Degree32BGeneric.twelfth,MultiplicationBudget.Degree32BGeneric.lo,add_zero,mul_one,pow_one,circuit,pow_two]

private theorem at0_0 : center false 0 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at0_1 : center false 1 = 3 := by change ((3 : ℤ) : ℝ) = _; norm_num
private theorem at0_2 : center false 2 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at0_3 : center false 3 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at0_4 : center false 4 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at0_5 : center false 5 = 2 := by change ((2 : ℤ) : ℝ) = _; norm_num
private theorem at0_6 : center false 6 = -1 := by change ((-1 : ℤ) : ℝ) = _; norm_num
private theorem at0_7 : center false 7 = 1 := by change ((1 : ℤ) : ℝ) = _; norm_num
private theorem at0_8 : center false 8 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at0_9 : center false 9 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at0_10 : center false 10 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at0_11 : center false 11 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at0_12 : center false 12 = 2 := by change ((2 : ℤ) : ℝ) = _; norm_num
private theorem at0_13 : center false 13 = -1 := by change ((-1 : ℤ) : ℝ) = _; norm_num
private theorem at0_14 : center false 14 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at0_15 : center false 15 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at0_16 : center false 16 = 3 := by change ((3 : ℤ) : ℝ) = _; norm_num
private theorem at0_17 : center false 17 = 1 := by change ((1 : ℤ) : ℝ) = _; norm_num
private theorem at0_18 : center false 18 = -1 := by change ((-1 : ℤ) : ℝ) = _; norm_num
private theorem at0_19 : center false 19 = 1 := by change ((1 : ℤ) : ℝ) = _; norm_num
private theorem at0_20 : center false 20 = -1 := by change ((-1 : ℤ) : ℝ) = _; norm_num
private theorem at0_21 : center false 21 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at0_22 : center false 22 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at0_23 : center false 23 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at0_24 : center false 24 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at0_25 : center false 25 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at0_26 : center false 26 = -3 := by change ((-3 : ℤ) : ℝ) = _; norm_num
private theorem at0_27 : center false 27 = -1 := by change ((-1 : ℤ) : ℝ) = _; norm_num
private theorem at0_28 : center false 28 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at0_29 : center false 29 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at0_30 : center false 30 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at1_0 : center true 0 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at1_1 : center true 1 = 3 := by change ((3 : ℤ) : ℝ) = _; norm_num
private theorem at1_2 : center true 2 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at1_3 : center true 3 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at1_4 : center true 4 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at1_5 : center true 5 = 2 := by change ((2 : ℤ) : ℝ) = _; norm_num
private theorem at1_6 : center true 6 = -1 := by change ((-1 : ℤ) : ℝ) = _; norm_num
private theorem at1_7 : center true 7 = 1 := by change ((1 : ℤ) : ℝ) = _; norm_num
private theorem at1_8 : center true 8 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at1_9 : center true 9 = 1 := by change ((1 : ℤ) : ℝ) = _; norm_num
private theorem at1_10 : center true 10 = -4 := by change ((-4 : ℤ) : ℝ) = _; norm_num
private theorem at1_11 : center true 11 = 3 := by change ((3 : ℤ) : ℝ) = _; norm_num
private theorem at1_12 : center true 12 = -1 := by change ((-1 : ℤ) : ℝ) = _; norm_num
private theorem at1_13 : center true 13 = -1 := by change ((-1 : ℤ) : ℝ) = _; norm_num
private theorem at1_14 : center true 14 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at1_15 : center true 15 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at1_16 : center true 16 = 3 := by change ((3 : ℤ) : ℝ) = _; norm_num
private theorem at1_17 : center true 17 = -1 := by change ((-1 : ℤ) : ℝ) = _; norm_num
private theorem at1_18 : center true 18 = 1 := by change ((1 : ℤ) : ℝ) = _; norm_num
private theorem at1_19 : center true 19 = -1 := by change ((-1 : ℤ) : ℝ) = _; norm_num
private theorem at1_20 : center true 20 = 1 := by change ((1 : ℤ) : ℝ) = _; norm_num
private theorem at1_21 : center true 21 = 2 := by change ((2 : ℤ) : ℝ) = _; norm_num
private theorem at1_22 : center true 22 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at1_23 : center true 23 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at1_24 : center true 24 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at1_25 : center true 25 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num
private theorem at1_26 : center true 26 = -3 := by change ((-3 : ℤ) : ℝ) = _; norm_num
private theorem at1_27 : center true 27 = -1 := by change ((-1 : ℤ) : ℝ) = _; norm_num
private theorem at1_28 : center true 28 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at1_29 : center true 29 = -2 := by change ((-2 : ℤ) : ℝ) = _; norm_num
private theorem at1_30 : center true 30 = 0 := by change ((0 : ℤ) : ℝ) = _; norm_num

theorem same_polynomial : model (center false) = model (center true) := by
  apply Polynomial.funext
  intro x
  rw [scalar_model,scalar_model]
  simp only [circuit,at0_0,at0_1,at0_2,at0_3,at0_4,at0_5,at0_6,at0_7,at0_8,at0_9,at0_10,at0_11,at0_12,at0_13,at0_14,at0_15,at0_16,at0_17,at0_18,at0_19,at0_20,at0_21,at0_22,at0_23,at0_24,at0_25,at0_26,at0_27,at0_28,at0_29,at0_30,at1_0,at1_1,at1_2,at1_3,at1_4,at1_5,at1_6,at1_7,at1_8,at1_9,at1_10,at1_11,at1_12,at1_13,at1_14,at1_15,at1_16,at1_17,at1_18,at1_19,at1_20,at1_21,at1_22,at1_23,at1_24,at1_25,at1_26,at1_27,at1_28,at1_29,at1_30]
  ring


def integerTarget : ℝ[X] :=
  C (12 : ℝ)*X^0+C (-20 : ℝ)*X^1+C (-2 : ℝ)*X^2+C (-4 : ℝ)*X^3+
  C (-7 : ℝ)*X^4+C (37 : ℝ)*X^5+C (-50 : ℝ)*X^6+C (-58 : ℝ)*X^7+
  C (62 : ℝ)*X^8+C (26 : ℝ)*X^9+C (-41 : ℝ)*X^10+C (63 : ℝ)*X^11+
  C (-133 : ℝ)*X^12+C (134 : ℝ)*X^13+C (156 : ℝ)*X^14+C (-247 : ℝ)*X^15+
  C (90 : ℝ)*X^16+C (55 : ℝ)*X^17+C (-32 : ℝ)*X^18+C (69 : ℝ)*X^19+
  C (-97 : ℝ)*X^20+C (-61 : ℝ)*X^21+C (218 : ℝ)*X^22+C (-63 : ℝ)*X^23+
  C (-157 : ℝ)*X^24+C (164 : ℝ)*X^25+C (-72 : ℝ)*X^27+C (31 : ℝ)*X^28+
  C (9 : ℝ)*X^29+C (-10 : ℝ)*X^30+C (1 : ℝ)*X^32

theorem common_target : model (center false) = integerTarget ∧ model (center true) = integerTarget := by
  suffices h : model (center false)=integerTarget from ⟨h,same_polynomial.symm.trans h⟩
  apply Polynomial.funext
  intro x
  rw [scalar_model]
  simp only [circuit,integerTarget,eval_add,eval_mul,eval_C,eval_pow,eval_X,at0_0,at0_1,at0_2,at0_3,at0_4,at0_5,at0_6,at0_7,at0_8,at0_9,at0_10,at0_11,at0_12,at0_13,at0_14,at0_15,at0_16,at0_17,at0_18,at0_19,at0_20,at0_21,at0_22,at0_23,at0_24,at0_25,at0_26,at0_27,at0_28,at0_29,at0_30]
  ring

theorem distinct_centers : center false 9 = 0 ∧ center true 9 = 1 := by
  exact ⟨at0_9,at1_9⟩

private structure G (x : V) where
  f : V → ℝ
  diff : V →L[ℝ] ℝ
  ok : HasStrictFDerivAt f diff x

private instance {x} : Add (G x) := ⟨fun a b => ⟨a.f+b.f,a.diff+b.diff,a.ok.add b.ok⟩⟩
private instance {x} : Mul (G x) := ⟨fun a b =>
  ⟨a.f*b.f,a.f x • b.diff+b.f x • a.diff,a.ok.mul b.ok⟩⟩
private def input (x : V) (i : Fin 31) : G x := ⟨fun z=>z i,ContinuousLinearMap.proj i,
  (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).hasStrictFDerivAt⟩
private def constG (x : V) (v : ℝ) : G x := ⟨fun _=>v,0,hasStrictFDerivAt_const _ _⟩
private def germ (x : V) (i : Fin 31) : G x := circuit (input x) (fun n => constG x ((i.val : ℝ)^n))
private def slope (x : V) : V →L[ℝ] V := ContinuousLinearMap.pi fun i => (germ x i).diff

private theorem germ_val (x y : V) (i : Fin 31) : (germ x i).f y = samples y i := by
  exact circuit_map (fun g : G x => g.f y) (fun _ _ => rfl) (fun _ _ => rfl) _ _

private theorem strict (x : V) : HasStrictFDerivAt samples (slope x) x := by
  apply hasStrictFDerivAt_pi'.mpr
  intro i
  exact (germ x i).ok

private def readJ {x : V} (j : Fin 31) (g : G x) : Jet ℝ := ⟨g.f x,g.diff (Pi.single j 1)⟩
private theorem matrix_slope (s : Bool) :
    LinearMap.toMatrix' (slope (center s)).toLinearMap = jac s ℝ := by
  ext i j
  have h := circuit_map (readJ (x:=center s) j) (fun _ _ => rfl)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      refine ⟨rfl,?_⟩
      change a.f _ * b.diff _ + b.f _ * a.diff _ = a.f _ * b.diff _ + a.diff _ * b.f _
      ring) (input (center s)) (fun n=>constG (center s) ((i.val : ℝ)^n))
  have param : readJ j ∘ input (center s) =
      fun k => (⟨(point s k : ℝ),if k=j then 1 else 0⟩ : Jet ℝ) := by
    funext k; by_cases h : k=j <;> simp [readJ,input,center,Function.comp_apply,h]
  have powers : readJ j ∘ (fun n=>constG (center s) ((i.val : ℝ)^n)) =
      fun n => (⟨(i.val : ℝ)^n,0⟩ : Jet ℝ) := by funext n; simp [readJ,constG,Function.comp_apply]
  rw [param,powers] at h
  have unit : (fun k : Fin 31 => if k=j then (1:ℝ) else 0) = Pi.single j 1 := by
    funext k; by_cases h : k=j <;> simp [Pi.single_apply,h]
  rw [LinearMap.toMatrix'_apply,unit]
  exact congrArg Jet.slope h

private theorem modular_unit (s : Bool) : IsUnit (jac s (ZMod 101)).det := by
  cases s with
  | false => exact B0.unit
  | true => exact B1.unit

private theorem real_det (s : Bool) : (jac s ℝ).det ≠ 0 :=
  MultiplicationBudget.Rank32.lift_det (jac s ℤ) (jac s ℝ) (jac s (ZMod 101))
    (jac_map s (Int.castRingHom ℝ)) (jac_map s (Int.castRingHom (ZMod 101))) (modular_unit s)

private theorem surjective (s : Bool) : Function.Surjective (slope (center s)) := by
  apply MultiplicationBudget.Chart.surj_of_det_ne
  have eq : (slope (center s)).toLinearMap.det = (jac s ℝ).det :=
    (LinearMap.det_toMatrix' _).symm.trans (congrArg Matrix.det (matrix_slope s))
  exact fun zero => real_det s (eq.symm.trans zero)

private def delta (z : V) : ℝ :=
  Degree32BLinear.prefixDelta (z 0) (z 1) (z 2) (z 3) (z 4)

private theorem delta_near (s : Bool) : {z | delta z ≠ 0} ∈ 𝓝 (center s) := by
  have cont : Continuous delta := by unfold delta Degree32BLinear.prefixDelta; fun_prop
  apply (isOpen_ne_fun cont continuous_const).mem_nhds
  change delta (center s) ≠ 0
  cases s <;> norm_num [delta,Degree32BLinear.prefixDelta,at0_0,at0_1,at0_2,at0_3,at0_4,
    at1_0,at1_1,at1_2,at1_3,at1_4]

private theorem guarded_samples : ∀ᶠ v in 𝓝 (samples (center false)),
    ∃ z w : V, z 9 < 1/2 ∧ 1/2 < w 9 ∧ delta z ≠ 0 ∧ delta w ≠ 0 ∧
      samples z=v ∧ samples w=v := by
  have atSide (s : Bool) (U : Set V) (hu : U ∈ 𝓝 (center s)) :
      samples '' U ∈ 𝓝 (samples (center s)) := by
    rw [← (strict (center s)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr (surjective s))]
    exact Filter.image_mem_map hu
  have h0 := atSide false ({z | z 9 < 1/2} ∩ {z | delta z ≠ 0}) (inter_mem
    ((isOpen_lt (continuous_apply 9) continuous_const).mem_nhds
      (by change center false 9 < 1/2; rw [distinct_centers.1]; norm_num)) (delta_near false))
  have h1 := atSide true ({z | 1/2 < z 9} ∩ {z | delta z ≠ 0}) (inter_mem
    ((isOpen_lt continuous_const (continuous_apply 9)).mem_nhds
      (by change 1/2 < center true 9; rw [distinct_centers.2]; norm_num)) (delta_near true))
  have same : samples (center true)=samples (center false) := by
    funext i; change circuit _ _=circuit _ _; rw [←scalar_model,←scalar_model,same_polynomial]
  rw [same] at h1
  filter_upwards [h0,h1] with v v₀ v₁
  obtain ⟨z,hz,ez⟩ := v₀
  obtain ⟨w,hw,ew⟩ := v₁
  exact ⟨z,w,hz.1,hw.1,hz.2,hw.2,ez,ew⟩

/-- The two local images meet in a neighbourhood of their common 31 sample values. -/
theorem two_sample_branches : ∀ᶠ v in 𝓝 (samples (center false)),
    ∃ z w : V, z 9 < 1/2 ∧ 1/2 < w 9 ∧ samples z=v ∧ samples w=v := by
  filter_upwards [guarded_samples] with v hv
  obtain ⟨z,w,hz,hw,_,_,ez,ew⟩ := hv
  exact ⟨z,w,hz,hw,ez,ew⟩

private theorem model_high (z : V) (j : ℕ) (hj : 31 ≤ j) :
    (model z).coeff j = if j=32 then 1 else 0 := by
  let x := MultiplicationBudget.Degree32BGeneric.prefixPoint z
  have h := MultiplicationBudget.Degree32BLinear.Top.mul x.topPair.1
    (MultiplicationBudget.Degree32BLinear.Top.mul x.topPair.2 x.topPair.2)
  obtain ⟨hm,hd,hn⟩ := h
  change (x.c*(x.d*x.d)).natDegree=32 at hd
  have hn' : (x.c*(x.d*x.d)).nextCoeff=0 := by simpa using hn
  have basisSmall : ∀ f ∈ Degree32BLinear.bBasis x.c x.d, f.natDegree < j :=
    (MultiplicationBudget.Degree32BLinear.basis_degree_list x _).mpr (fun n hn =>
      (show n ≤ 28 from (show ∀ t ∈ MultiplicationBudget.Degree32BLinear.pivDegrees, t ≤ 28 by decide) n hn).trans_lt
        (by omega))
  change (x.c*x.d^2+Normal.linearPart (Degree32BLinear.bBasis x.c x.d) _).coeff j = _
  rw [coeff_add,MultiplicationBudget.Degree32BLinear.linearPart_high _ _ j basisSmall,add_zero,pow_two]
  by_cases he : j=32
  · subst j; rw [if_pos rfl,←hd,coeff_natDegree,hm.leadingCoeff]
  · rw [if_neg he]
    by_cases eq : j=31
    · subst j
      rw [nextCoeff_of_natDegree_pos (by omega),hd] at hn'
      exact hn'
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

def makePoly (y : V) : ℝ[X] := MultiplicationBudget.Degree32BGeneric.centeredPoly y
private def observations (y : V) (i : Fin 31) : ℝ := (makePoly y).eval (i.val : ℝ)

private theorem observations_cont : Continuous observations := by
  apply continuous_pi
  intro i
  simp only [observations,makePoly,MultiplicationBudget.Degree32BGeneric.centeredPoly,
    eval_add,eval_pow,eval_X,eval_finset_sum,eval_mul,eval_C]
  fun_prop

private theorem sample_identifies (z : V) (y : V) (eq : samples z=observations y) :
    model z=makePoly y := by
  have ⟨d,c,s,_⟩ := MultiplicationBudget.Degree32BGeneric.centeredPoly_data y
  have deg : (model z - makePoly y).natDegree≤30 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub,model_high _ _ (by omega)]
    by_cases h32 : j=32
    · subst j; simp [makePoly,c]
    · rw [if_neg h32]
      by_cases h31 : j=31
      · subst j; simp [makePoly,s]
      · have hi : (makePoly y).natDegree < j := d.trans_lt (by omega)
        rw [coeff_eq_zero_of_natDegree_lt hi,sub_zero]
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f:=fun i : Fin 31 => (i.val : ℝ))
  · intro i j h
    apply Fin.ext
    change (i.val : ℝ)=(j.val : ℝ) at h
    exact_mod_cast h
  · intro i
    rw [eval_sub,scalar_model,sub_eq_zero]; exact congrFun eq i
  · simpa using Nat.lt_succ_of_le deg

private theorem guarded_polynomials :
    ∀ᶠ y in 𝓝 (targetCoordinates (model (center false))),
      ∃ z w : V, z 9 < 1/2 ∧ 1/2 < w 9 ∧ delta z ≠ 0 ∧ delta w ≠ 0 ∧
        model z=makePoly y ∧ model w=makePoly y := by
  let y₀ := targetCoordinates (model (center false))
  have nominal : model (center false)=makePoly y₀ := by
    ext j
    have ⟨d,c,s,low⟩ := MultiplicationBudget.Degree32BGeneric.centeredPoly_data y₀
    by_cases h : j<31
    · exact (congrFun low ⟨j,h⟩).symm
    · rw [model_high _ _ (by omega)]
      by_cases h32 : j=32
      · subst j; simp [makePoly,c]
      · rw [if_neg h32]; by_cases h31 : j=31
        · subst j; exact s.symm
        · exact (coeff_eq_zero_of_natDegree_lt (d.trans_lt (by omega))).symm
  have at_center : observations y₀=samples (center false) := by
    funext i
    change (makePoly y₀).eval _=_
    rw [←nominal,scalar_model]; rfl
  have mapped := observations_cont.tendsto y₀
  rw [at_center] at mapped
  filter_upwards [mapped.eventually guarded_samples] with y hy
  obtain ⟨z,w,hz,hw,dz,dw,ez,ew⟩ := hy
  exact ⟨z,w,hz,hw,dz,dw,sample_identifies z _ ez,sample_identifies w _ ew⟩

/-- Every sufficiently close centered monic target has two B preimages
whose degree-eight coefficients in the twelfth register are separated. -/
theorem two_polynomial_branches :
    ∀ᶠ y in 𝓝 (targetCoordinates (model (center false))),
      ∃ z w : V, z 9 < 1/2 ∧ 1/2 < w 9 ∧ model z=makePoly y ∧ model w=makePoly y := by
  filter_upwards [guarded_polynomials] with y hy
  obtain ⟨z,w,hz,hw,_,_,ez,ew⟩ := hy
  exact ⟨z,w,hz,hw,ez,ew⟩

private theorem actual_wire (z : V) (reg : delta z ≠ 0) :
    ∃ t : Fin 35 → ℝ, model z = Rank32.wire .product20 (fun i => C (t i)) X ∧
      (Degree32BLinear.wireD t).coeff 8 = z 9 := by
  let b := MultiplicationBudget.Degree32BGeneric.prefixPoint z
  obtain ⟨⟨cm,dc,_⟩,⟨dm,dd,_⟩⟩ := b.topPair
  have zero : b.rem (model z)=0 := (Degree32BLinear.bModel_iff _ _ _ cm dm dc dd).mpr
    ⟨_,List.length_ofFn,rfl⟩
  obtain ⟨t,eq,_,ed,_,_⟩ := Degree32BLinear.wire_of_peel_zero (model z)
    (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9)
    (z 10) (z 11) (z 12) (z 13) (z 14) (z 15) (z 16) reg zero
  refine ⟨t,eq,?_⟩
  rw [ed]
  simp only [Degree32BLinear.twelve,Degree32BLinear.low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

/-- Two actual real six-product wires yield every target in this neighbourhood.
Their normalized degree-twelve registers differ in the degree-eight coefficient. -/
theorem two_actual_wires :
    ∀ᶠ y in 𝓝 (targetCoordinates integerTarget), ∃ a b : Fin 35 → ℝ,
      Rank32.wire .product20 (fun i => C (a i)) X = makePoly y ∧
      Rank32.wire .product20 (fun i => C (b i)) X = makePoly y ∧
      (Degree32BLinear.wireD a).coeff 8 < 1/2 ∧ 1/2 < (Degree32BLinear.wireD b).coeff 8 := by
  rw [← common_target.1]
  filter_upwards [guarded_polynomials] with y hy
  obtain ⟨z,w,hz,hw,dz,dw,ez,ew⟩ := hy
  obtain ⟨a,ha,da⟩ := actual_wire z dz
  obtain ⟨b,hb,db⟩ := actual_wire w dw
  exact ⟨a,b,ha.symm.trans ez,hb.symm.trans ew,da ▸ hz,db ▸ hw⟩

/-- Any nonzero polynomial relation for the native d8 coordinate over the
31 real target coefficients has degree at least two in the d8 indeterminate. -/
theorem d8_relation_degree (Q : (MvPolynomial (Fin 31) ℝ)[X]) (nonzero : Q ≠ 0)
    (relation : ∀ z : V, (Q.map (MvPolynomial.eval (targetCoordinates (model z)))).IsRoot (z 9)) :
    2 ≤ Q.natDegree := by
  obtain ⟨U,sub,opened,center_mem⟩ := mem_nhds_iff.mp two_polynomial_branches
  apply BBranchCoordinate.degree_of_open_branches Q nonzero opened ⟨_,center_mem⟩
  intro v hv
  obtain ⟨z,w,hz,hw,ez,ew⟩ := sub hv
  have low : targetCoordinates (makePoly v) = v :=
    (MultiplicationBudget.Degree32BGeneric.centeredPoly_data v).2.2.2
  have rz : (Q.map (MvPolynomial.eval v)).IsRoot (z 9) := by
    simpa only [ez,low] using relation z
  have rw' : (Q.map (MvPolynomial.eval v)).IsRoot (w 9) := by
    simpa only [ew,low] using relation w
  let r : Fin 2 → ℝ := ![z 9,w 9]
  have ne : z 9 ≠ w 9 := ne_of_lt (hz.trans hw)
  refine ⟨r,?_,?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [r]
  · intro i
    fin_cases i
    · exact rz
    · exact rw'

#print axioms common_target
#print axioms same_polynomial
#print axioms two_polynomial_branches
#print axioms two_actual_wires
#print axioms d8_relation_degree

end
end MultiplicationBudget.TwoRationalBranches
