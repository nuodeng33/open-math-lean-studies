import SecondPoleLinkHighExpansion
import SixthReciprocalTruncation
import SecondPoleLinkMiddleRange

/-! The quadratic coefficient of the high reciprocal in an arbitrary
base ring. The correction wbar has zero constant coefficient. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {R : Type} [CommRing R] [Nontrivial R]

theorem second_quadratic_split {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) :
    let Q := Y/ₘT
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    let L := lOf Y T
    let D := V-W*U
    let K := U*L/ₘV
    K.natDegree≤2 ∧ K.coeff 2=L.coeff 6 ∧ K.coeff 1=L.coeff 5 ∧
    shiftH1 Q V U=W*U+K ∧ shiftR2 Q V U=C (D.coeff 4)*V+U*(K-D) := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let L := lOf Y T
  let D := V-W*U
  let K := U*L/ₘV
  let P := pOf Y T
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  have hd : D.natDegree≤4 := (wbar_mul_slots hv hw).1
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree≤7 from Nat.le_of_lt_succ (l_bound hy ht)) hl (by decide)
  have hQ : Q=P+V*T := by rw [mul_comm V T];exact (modByMonic_add_div Q T).symm
  have hT : T=L+V*W := (modByMonic_add_div T V).symm
  have hH : shiftH0 Q V=P/ₘV+T := by
    unfold shiftH0
    rw [hQ,add_divByMonic,mul_divByMonic_cancel_left _ hv.monic]
  have hP : (P/ₘV).natDegree≤3 := by
    have h : P.natDegree<12 := p_bound ht
    rw [natDegree_divByMonic _ hv.monic,hv.degree]
    omega
  have hPu : (U*(P/ₘV)).natDegree≤7 := natDegree_mul_le.trans (by rw [hu.degree];omega)
  have h0 : U*(P/ₘV)/ₘV=0 := (divByMonic_eq_zero_iff hv.monic).2
    (degree_lt_of_bound hPu hv.monic hv.degree (by decide))
  have h1 : shiftH1 Q V U=W*U+K := by
    unfold shiftH1
    rw [hH,mul_add,add_divByMonic,h0,zero_add,hT,mul_add,show U*(V*W)=V*(W*U) by ring,
      add_divByMonic,mul_divByMonic_cancel_left _ hv.monic,add_comm]
  have hK : K.natDegree≤2 := by
    have h : (U*L).natDegree≤10 := natDegree_mul_le.trans (by rw [hu.degree];omega)
    unfold K
    rw [natDegree_divByMonic _ hv.monic,hv.degree]
    omega
  have hrest : (U*L%ₘV).natDegree<8 := rem_bound hv.monic hv.degree (by decide)
  have he : U*L=U*L%ₘV+V*K := (modByMonic_add_div (U*L) V).symm
  have k2 : K.coeff 2=L.coeff 6 := by
    have h := congrArg (fun p : R[X] => p.coeff 10) he
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (U*L%ₘV).natDegree<10),
      high_coeff_mul hu.degree.le hL,high_coeff_mul hv.degree.le hK,hu.top,hv.top] at h
    simpa using h.symm
  have k1 : K.coeff 1=L.coeff 5 := by
    have h := congrArg (fun p : R[X] => p.coeff 9) he
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (U*L%ₘV).natDegree<9),
      coeff_mul_next_bound hu.degree.le hL (by decide) (by decide),
      coeff_mul_next_bound hv.degree.le hK (by decide) (by decide),
      hu.top,hv.top,hu.prev (by decide),hv.prev (by decide)] at h
    simpa using h.symm
  refine ⟨hK,k2,k1,h1,?_⟩
  let B := C (D.coeff 4)*V+U*(K-D)
  have hkd := bound_sub_same (hK.trans (by decide : 2≤4)) hd
  have hB : B.natDegree≤8 := bound_add_same
    ((natDegree_C_mul_le ..).trans hv.degree.le) (natDegree_mul_le.trans (by rw [hu.degree];omega))
  have hB8 : B.coeff 8=0 := by
    unfold B
    rw [coeff_add,coeff_C_mul,hv.top,high_coeff_mul hu.degree.le hkd,hu.top,
      coeff_sub K D,coeff_eq_zero_above hK (by decide : 2<4)]
    ring
  have hB' := degree_drop_of_coeff hB hB8 (by decide)
  have hx : U*shiftH1 Q V U=B+V*(U-C (D.coeff 4)) := by
    rw [h1]
    unfold B D
    ring
  change (U*shiftH1 Q V U)%ₘV=B
  rw [hx,add_modByMonic,self_mul_modByMonic hv.monic,add_zero]
  exact (modByMonic_eq_self_iff hv.monic).2 (degree_lt_of_bound hB' hv.monic hv.degree (by decide))

#print axioms second_quadratic_split

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {R : Type} [CommRing R]

def cubicR (a b c e G H I : R) := e-(a-G)*I-(b-H)*H-G*(c-I-G*(a-G))

def cubicS (a b c d f G H I : R) := f-(b-H)*I-H*(c-I-G*(a-G))+(a-G)*(d-a*H-b*G+2*G*H)

variable [Nontrivial R]

theorem quadratic_slots {Y T : R[X]} (hy : Centered Y 32) (ht : Centered T 12)
    (hl : (lOf Y T).coeff 7=0) :
    let Q := Y/ₘT
    let V := vOf Y T
    let W := wOf Y T
    let U := wbar V W
    let L := lOf Y T
    let a := V.coeff 6
    let b := V.coeff 5
    let c := V.coeff 4
    let d := V.coeff 3
    let G := W.coeff 2
    let H := W.coeff 1
    let I := W.coeff 0
    (shiftR2 Q V U).coeff 6=L.coeff 6-cubicR a b c (V.coeff 2) G H I ∧
    (shiftR2 Q V U).coeff 5=L.coeff 5-cubicS a b c d (V.coeff 1) G H I := by
  let Q := Y/ₘT
  let V := vOf Y T
  let W := wOf Y T
  let U := wbar V W
  let L := lOf Y T
  let D := V-W*U
  let K := U*L/ₘV
  have hv : Centered V 8 := v_top hy ht
  have hw : Centered W 4 := w_top hy ht
  have hu : Centered U 4 := wbar_top _ _
  obtain ⟨hk,h2,h1,_,hr⟩ := second_quadratic_split hy ht hl
  have hd : (K-D).natDegree≤4 :=
    bound_sub_same (hk.trans (by decide : 2≤4)) (wbar_mul_slots hv hw).1
  have u0 : U.coeff 0=0 := by simp [U,wbar]
  have u1 : U.coeff 1=V.coeff 5-W.coeff 1 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have u2 : U.coeff 2=V.coeff 6-W.coeff 2 := by
    unfold U wbar
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_X_pow,coeff_X_pow,coeff_X]
    norm_num
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  have u3 : U.coeff 3=0 := hu.prev (by decide)
  have d4 : D.coeff 4=V.coeff 4-W.coeff 0-W.coeff 2*(V.coeff 6-W.coeff 2) := by
    rw [show D=V-W*U from rfl,coeff_sub,coeff_window hw.degree.le hu.degree.le 4 (by decide)]
    change V.coeff 4-(0+W.coeff 0*U.coeff 4+W.coeff 1*U.coeff 3+W.coeff 2*U.coeff 2+
      W.coeff 3*U.coeff 1+W.coeff 4*U.coeff 0)=_
    rw [hu.top,u3,u2,w3,u0]
    ring
  have d2 : D.coeff 2=V.coeff 2-W.coeff 0*(V.coeff 6-W.coeff 2)-
      W.coeff 1*(V.coeff 5-W.coeff 1) := by
    rw [show D=V-W*U from rfl,coeff_sub,coeff_window hw.degree.le hu.degree.le 2 (by decide)]
    change V.coeff 2-(0+W.coeff 0*U.coeff 2+W.coeff 1*U.coeff 1+W.coeff 2*U.coeff 0)=_
    rw [u2,u1,u0]
    ring
  have d1 : D.coeff 1=V.coeff 1-W.coeff 0*(V.coeff 5-W.coeff 1) := by
    rw [show D=V-W*U from rfl,coeff_sub,coeff_window hw.degree.le hu.degree.le 1 (by decide)]
    change V.coeff 1-(0+W.coeff 0*U.coeff 1+W.coeff 1*U.coeff 0)=_
    rw [u1,u0]
    ring
  have k4 : K.coeff 4=0 := coeff_eq_zero_above hk (by decide)
  have k3 : K.coeff 3=0 := coeff_eq_zero_above hk (by decide)
  have h6 : (U*(K-D)).coeff 6=L.coeff 6-D.coeff 2-(V.coeff 6-W.coeff 2)*D.coeff 4 := by
    rw [coeff_window hu.degree.le hd 6 (by decide)]
    change 0+U.coeff 2*(K-D).coeff 4+U.coeff 3*(K-D).coeff 3+U.coeff 4*(K-D).coeff 2=_
    rw [u2,u3,hu.top,coeff_sub K D,coeff_sub K D,coeff_sub K D,k4,h2]
    ring
  have h5 : (U*(K-D)).coeff 5=L.coeff 5-D.coeff 1-(V.coeff 5-W.coeff 1)*D.coeff 4-
      (V.coeff 6-W.coeff 2)*D.coeff 3 := by
    rw [coeff_window hu.degree.le hd 5 (by decide)]
    change 0+U.coeff 1*(K-D).coeff 4+U.coeff 2*(K-D).coeff 3+
      U.coeff 3*(K-D).coeff 2+U.coeff 4*(K-D).coeff 1=_
    rw [u1,u2,u3,hu.top,coeff_sub K D,coeff_sub K D,coeff_sub K D,coeff_sub K D,k4,k3,h1]
    ring
  have d3 : D.coeff 3=hVW V W := (wbar_mul_slots hv hw).2
  dsimp only
  rw [hr,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,h6,h5,d2,d1,d3,d4]
  unfold cubicR cubicS hVW
  constructor <;> ring

#print axioms cubicR
#print axioms cubicS
#print axioms quadratic_slots

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! A cubic row gives a bound for the scaled u whenever its own
direction is a unit. The coefficient error estimate is shared by
both rows and requires no prior information about u. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [CommRing R] [IsLocalRing R] [CharZero (IsLocalRing.ResidueField R)]
  (v : Valuation K Γ) (i : R →+* K) (hi : Function.Injective i)
  (hv : ∀ x, (∃ a, i a=x) ↔ v x≤1)
local notation "ρ" => IsLocalRing.residue R

def cubicPrimary (X α F S Q : R) : R := -24*α*X^3+5*F*X^2-Q*X^2-3*X*S

include hv in
omit [CharZero (IsLocalRing.ResidueField R)] [IsLocalRing R] in
theorem cubic_approximates (x u μ A B a f s t c₀ c₁ c₂ : K)
    (X α F S Q : R) (h3 : v 3=1)
    (hm : v μ<1) (ha : A≠0)
    (hX : i X=μ*x) (hα : i α=a/A) (hF : i F=μ*f/A)
    (hS : i S=μ^2*s/A) (hQ : i Q=μ*t/A)
    (hb : v μ*v B≤v A) (h₀ : v c₀≤v B) (h₁ : v c₁≤v B)
    (h₂ : v μ*v (3*c₂-5*f+t)<v A)
    (hrow : c₀+x*c₁+x^2*c₂+x^3*(-8*a)+f*u-x*s=0) :
    v (i (cubicPrimary X α F S Q)+3*i F*(μ^2*u))<1 := by
  let D := 3*c₂-5*f+t
  have h : i (cubicPrimary X α F S Q)+3*i F*(μ^2*u) =
      -(3*(μ^3*c₀)+3*i X*(μ^2*c₁)+(i X)^2*(μ*D))/A := by
    unfold cubicPrimary D
    simp only [map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,hX,hα,hF,hS,hQ]
    apply mul_right_cancel₀ ha
    linear_combination (norm := (field_simp;ring)) 3*μ^3*hrow
  have hA := pos_iff_ne_zero.mpr ((_root_.map_ne_zero v).mpr ha)
  have hX' := (hv _).mp ⟨X,rfl⟩
  have h₀' : v (3*(μ^3*c₀)) < v A := by
    rw [map_mul,h3,one_mul,map_mul,map_pow,pow_succ,mul_assoc]
    have h2 : (v μ)^2<1 := by
      rw [pow_two]
      exact (mul_le_of_le_one_left zero_le hm.le).trans_lt hm
    have hs' := (mul_le_mul_of_nonneg_left h₀ zero_le).trans hb
    exact (mul_le_mul_of_nonneg_left hs' zero_le).trans_lt (mul_lt_of_lt_one_left hA h2)
  have h₁' : v (3*i X*(μ^2*c₁))<v A := by
    rw [map_mul,map_mul,h3,one_mul,map_mul,map_pow,pow_two,mul_assoc (v μ)]
    have hs' := (mul_le_mul_of_nonneg_left h₁ zero_le).trans hb
    exact (mul_le_of_le_one_left zero_le hX').trans_lt
      ((mul_le_mul_of_nonneg_left hs' zero_le).trans_lt (mul_lt_of_lt_one_left hA hm))
  have h₂' : v ((i X)^2*(μ*D))<v A := by
    rw [map_mul,map_pow,map_mul]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hX')).trans_lt h₂
  rw [h,map_div₀,v.map_neg]
  exact (div_lt_one₀ hA).mpr (v.map_add_lt (v.map_add_lt h₀' h₁') h₂')

include hi hv in
omit [CharZero (IsLocalRing.ResidueField R)] in
theorem cubic_integral (X α F S Q : R) (U : K)
    (h3 : v 3=1) (hu : ρ F≠0)
    (hz : v (i (cubicPrimary X α F S Q)+3*i F*U)<1) :
    v U≤1 := by
  let w := i (cubicPrimary X α F S Q)
  have hf := (residue_unit v i hi hv F).mp hu
  have h : v w≤1 := (hv _).mp ⟨_,rfl⟩
  have h' : v (w+3*i F*U-w)≤1 := v.map_sub_le hz.le h
  rwa [add_sub_cancel_left,map_mul,map_mul,h3,hf,one_mul,one_mul] at h'

include hi hv in
theorem cubic_residue (X α F S Q U : R)
    (hz : v (i (cubicPrimary X α F S Q)+3*i F*i U)<1) :
    -8*ρ α*(ρ X)^3+5*ρ F*(ρ X)^2/3+ρ F*ρ U-ρ Q*(ρ X)^2/3-ρ X*ρ S=0 := by
  have hh : ρ (cubicPrimary X α F S Q+3*F*U)=0 := by
    apply strict_zero v i hi hv
    rwa [map_add,map_mul,map_mul,map_ofNat]
  unfold cubicPrimary at hh
  simp only [map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat] at hh
  linear_combination hh/3

#print axioms cubicPrimary
#print axioms cubic_approximates
#print axioms cubic_integral
#print axioms cubic_residue

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
