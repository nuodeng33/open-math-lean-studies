import FirstPoleFreeDef
import FirstPoleFreeDouble
import FirstPoleWideThin

/-! Two identities for the second coefficient of the reciprocal. The eliminated target row controls its scaled error without a bound on the auxiliary parameter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 7200000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear
section
variable {V W L Q : K[X]}

def nSix (V W L : K[X]) :=
  let a := V.coeff 6
  let b := V.coeff 5
  let k := W.coeff 2
  let l := W.coeff 1
  (a-2*k)*(W.coeff 0-k^2)+L.coeff 6+b*l-l^2-
    (V.coeff 2-V.coeff 4*k+k^3)

theorem second_slots (v : Centered V 8) (w : Centered W 4) (L : K[X]) :
    let S := secondBase V W L
    let T := wbar V W*S-C (secondHead V W)*V
    T.coeff 6=nSix V W L ∧
      mixedRow W T=lambdaCol V W*T.coeff 6+
      kCol V W*T.coeff 5+adjustedH V W*
        (kCol V W*(V.coeff 6-W.coeff 2)+V.coeff 4-W.coeff 0) := by
  intro S T
  obtain ⟨d,h4⟩ := base_degree v w L
  have h3 : S.coeff 3= -adjustedH V W := by
    unfold S
    rw [secondBase,coeff_add,coeff_eq_zero_above (first_degree W L) (by decide : 2<3),
      add_zero,coeff_sub,coeff_action_three]
    unfold adjustedH
    ring
  have h2 : S.coeff 2=(V.coeff 6-W.coeff 2)*W.coeff 0+
      (V.coeff 5-W.coeff 1)*W.coeff 1-V.coeff 2+L.coeff 6 := by
    unfold S secondBase
    rw [coeff_add,coeff_sub,wbar,add_mul,add_mul,firstQuot]
    norm_num [-map_sub,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',coeff_X_mul,coeff_C,coeff_X_pow,coeff_X]
  have h6 : T.coeff 6=S.coeff 2-W.coeff 2*secondHead V W := by
    unfold T
    rw [coeff_sub,coeff_C_mul,coeff_action (i:=6) V W S (by decide)]
    change S.coeff 2+(V.coeff 6-W.coeff 2)*S.coeff 4+(V.coeff 5-W.coeff 1)*S.coeff 5-_=_
    rw [show S.coeff 4=secondHead V W from h4,
      show S.coeff 5=0 from coeff_eq_zero_above d (by decide)]
    ring
  have h5 : T.coeff 5=S.coeff 1+(V.coeff 6-W.coeff 2)*S.coeff 3-W.coeff 1*secondHead V W := by
    unfold T
    rw [coeff_sub,coeff_C_mul,coeff_action (i:=5) V W S (by decide)]
    change S.coeff 1+(V.coeff 6-W.coeff 2)*S.coeff 3+(V.coeff 5-W.coeff 1)*S.coeff 4-_=_
    rw [show S.coeff 4=secondHead V W from h4]
    ring
  constructor
  · rw [h6,h2]
    unfold nSix secondHead
    ring
  unfold mixedRow
  rw [h6,h5,h3]
  unfold T
  rw [coeff_sub,coeff_C_mul,coeff_action_three]
  unfold kCol lambdaCol secondHead adjustedH
  ring

#print axioms second_slots
end

section
def perturb (ω : K) (V W L : K[X]) :=
  let b := V.coeff 5
  let k := W.coeff 2
  let d := V.coeff 2-V.coeff 4*k+k^3
  6*d+4*L.coeff 6-273*k^3+b^2+16*b*ω+13*ω^2

def correction (t ω : K) (Y V W L : K[X]) :=
  let a := V.coeff 6
  let b := V.coeff 5
  let c := V.coeff 4
  let k := W.coeff 2
  let m := W.coeff 0
  (t*(Y.coeff 23/ω)-2*(a+k)*(t*(Y.coeff 25/ω))-
    t*(adjustedH V W/ω)*hHead a c k m-
    t*(a-2*k)*(b/ω*bHead a c k+3*ellHead a c k m+6*(m-k^2))-
    t*(Y.coeff 29/ω)/3*perturb ω V W L)/6

variable [CharZero K] {V W L P Y : K[X]} {z t ω : K}

theorem corrected_second (n : ω≠0) (u : z*t=1) (m : W.coeff 1=3*ω)
    (a : Y.coeff 29=3*V.coeff 5+2*W.coeff 1)
    (b : Y.coeff 23-2*(V.coeff 6+W.coeff 2)*Y.coeff 25=oddCombination V W L P) :
    -nSix V W L=(-10*L.coeff 6+80*ω^2-2*(adjustedJ W L/ω)-P.coeff 11/ω)/6+
      z*correction t ω Y V W L := by
  have e : z*correction t ω Y V W L=correction 1 ω Y V W L := by
    have f : correction t ω Y V W L=t*correction 1 ω Y V W L := by
      unfold correction
      dsimp only
      ring
    rw [f,←mul_assoc,u,one_mul]
  rw [e]
  have g := sub_eq_iff_eq_add.mp b
  unfold correction
  dsimp only
  rw [g,a]
  unfold nSix oddCombination perturb
  dsimp only
  rw [m]
  unfold hHead bHead ellHead
  field_simp [n]
  ring

#print axioms corrected_second
end

section
variable {A : ValuationSubring K} {ω z : K}
variable {T V W L P O : K[X]} {t c s r : K}

variable (h : Window A ω T V W L P O t c s r z)
include h

theorem correction_bound [CharZero (ResidueField A)] {Y : K[X]}
    (yk : ∀ i, i%2=1 → A.valuation (t*(Y.coeff i/ω))≤1)
    (kh : A.valuation (t*(V.coeff 6-2*W.coeff 2))≤1)
    (hh : A.valuation (t*(adjustedH V W/ω))≤1) :
    A.valuation (correction t ω Y V W L)≤1 := by
  have v5 := (reads.odd (i:=5) h.ne h.good.v0 (by decide)).1
  have y23 := yk 23 (by decide)
  have y25 := yk 25 (by decide)
  have y29 : A.valuation (t*(Y.coeff 29/ω)/3)≤1 := by
    have q : A.valuation 3=1 := val_unit (three (A:=A)) (by norm_num)
    rw [map_div₀,q,div_one]
    exact yk 29 (by decide)
  have s6 : A.valuation 6=1 := val_unit (natural (A:=A) 6) (by norm_num)
  have c2 : A.valuation 2≤1 := (natural (A:=A) 2).1
  have c3 : A.valuation 3≤1 := (natural (A:=A) 3).1
  have c4 : A.valuation 4≤1 := (natural (A:=A) 4).1
  have c6 : A.valuation 6≤1 := (natural (A:=A) 6).1
  have c8 : A.valuation 8≤1 := (natural (A:=A) 8).1
  have c9 : A.valuation 9≤1 := (natural (A:=A) 9).1
  have c13 : A.valuation 13≤1 := (natural (A:=A) 13).1
  have c15 : A.valuation 15≤1 := (natural (A:=A) 15).1
  have c16 : A.valuation 16≤1 := (natural (A:=A) 16).1
  have c19 : A.valuation 19≤1 := (natural (A:=A) 19).1
  have c42 : A.valuation 42≤1 := (natural (A:=A) 42).1
  have c50 : A.valuation 50≤1 := (natural (A:=A) 50).1
  have c97 : A.valuation 97≤1 := (natural (A:=A) 97).1
  have c273 : A.valuation 273≤1 := (natural (A:=A) 273).1
  unfold correction
  dsimp only
  rw [map_div₀,s6,div_one]
  unfold hHead bHead ellHead perturb
  dsimp only
  repeat' first
    | assumption
    | exact (h.good.v0 _).1
    | exact (h.good.w _).1
    | exact (h.good.l _).1
    | exact h.small.le
    | refine A.valuation.map_add_le ?_ ?_
    | refine A.valuation.map_sub_le ?_ ?_
    | refine Six.times_bounded A.valuation ?_ ?_
    | rw [A.valuation.map_neg]
    | rw [map_pow];refine pow_le_one₀ zero_le ?_

#print axioms correction_bound

omit h in
theorem cutoff_target [CharZero K] [Algebra PencilField K]
    (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (a : A.valuation (t*parameter K/ω)≤1)
    (i : ℕ) (p : i%2=1) :
    A.valuation (t*((AffineB.F x.val).coeff i/ω))≤1 := by
  have b := reads.odd (i:=i) (parameter_ne K)
    (target_grade A.valuation (A.valuation (parameter K)) hc x le_rfl) p
  have eq : t*((AffineB.F x.val).coeff i/ω)=t*parameter K/ω*((AffineB.F x.val).coeff i/parameter K) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    linear_combination -t*(AffineB.F x.val).coeff i*ω⁻¹*(mul_inv_cancel₀ (parameter_ne K))
  rw [eq]
  exact Six.times_bounded A.valuation a b.1

#print axioms cutoff_target
end

end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
