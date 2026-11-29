import MatrixCertificates.MultiplicationClassifyResult
import MatrixCertificates.Degree32BLinear
import MatrixCertificates.MultiplicationCubicTail
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor

/-! Reduction of degree-32 density to the ambient closure at targets with
a prescribed fivefold root. All corrections in the lifting argument use
the actual quartic register of the approximating wire. -/
namespace MultiplicationBudget.Fivefold
open Polynomial Filter Topology
noncomputable section

abbrev Vec := Fin 33→ℝ
def coeffs (p : ℝ[X]) : Vec := fun i=>p.coeff i
/-- Negative of the centroid of the roots, expressed by the top two coefficients. -/
def offset (v : Vec) : ℝ := v 31/(32*v 32)

private theorem top_ne (p : ℝ[X]) (h : p.natDegree=32) : p.coeff 32≠0 := by
  rw [← h,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (by intro z; simp [z] at h)

private theorem real_root29 (g : ℝ[X]) (h : g.natDegree=29) : ∃ t : ℝ, g.eval t=0 := by
  let f := g*g.comp (-X)
  have gn : g≠0 := by intro z; simp [z] at h
  have gc : (g.comp (-X)).natDegree=29 := by simp [natDegree_comp,h]
  have cn : g.comp (-X)≠0 := by intro z; simp [z] at gc
  have df : f.natDegree=58 := by dsimp only [f]; rw [natDegree_mul gn cn,h,gc]
  have negative : f.leadingCoeff<0 := by
    simp only [f,leadingCoeff_mul,comp_neg_X_leadingCoeff_eq,h]
    norm_num [gn]
  have bot := f.tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.mp (by omega)) negative.le
  obtain ⟨x,hx⟩ := (bot.eventually_lt_atBot 0).exists
  change (g*g.comp (-X)).eval x<0 at hx
  rw [eval_mul,eval_comp,eval_neg,eval_X] at hx
  rcases mul_neg_iff.mp hx with ⟨a,b⟩|⟨a,b⟩
  · exact intermediate_value_univ (a:=-x) (b:=x) g.continuous ⟨b.le,a.le⟩
  · exact intermediate_value_univ (a:=x) (b:=-x) g.continuous ⟨a.le,b.le⟩

/-- Hasse derivatives are Taylor coefficients. This equation is precisely
p'''(t)−(t−μ)p''''(t)=0 after multiplying by 3!, where μ is the centroid. -/
theorem normalizing_shift (p : ℝ[X]) (hp : p.natDegree=32) (g : ℝ) :
    ∃ t : ℝ, (taylor t p).coeff 3 = 4*(t+g)*(taylor t p).coeff 4 := by
  let D := hasseDeriv 3 p-C 4*((X+C g)*hasseDeriv 4 p)
  have d3 : (hasseDeriv 3 p).natDegree≤29 := by simpa [hp] using natDegree_hasseDeriv_le p 3
  have d4 : (hasseDeriv 4 p).natDegree≤28 := by simpa [hp] using natDegree_hasseDeriv_le p 4
  have bound : D.natDegree≤29 := by
    apply (natDegree_sub_le ..).trans (max_le d3 ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)))
    simp only [natDegree_X_add_C]; omega
  have leading : D.coeff 29= -(138880:ℝ)*p.coeff 32 := by
    simp only [D,coeff_sub,coeff_C_mul,add_mul,coeff_add,coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (d4.trans_lt (by decide : 28<29)),mul_zero,add_zero,hasseDeriv_coeff]
    norm_num [show Nat.choose 32 3=4960 by decide +kernel,show Nat.choose 32 4=35960 by decide +kernel]; ring
  have deg := Nat.le_antisymm bound (le_natDegree_of_ne_zero (leading ▸ mul_ne_zero (by norm_num) (top_ne p hp)))
  obtain ⟨t,root⟩ := real_root29 D deg
  refine ⟨t,?_⟩
  simpa only [taylor_coeff,D,eval_sub,eval_mul,eval_C,eval_add,eval_X,sub_eq_zero,mul_assoc] using root

private def translate (t : ℝ) (v : Vec) (j : Fin 33) : ℝ :=
  ∑ i : Fin 33, v i*(t^(i.val-j.val)*(i.val.choose j.val : ℝ))

private theorem translate_coeffs (t : ℝ) (p : ℝ[X]) (hp : p.natDegree≤32) :
    coeffs (taylor t p)=translate t (coeffs p) := by
  funext j
  unfold coeffs translate
  rw [Fin.sum_univ_eq_sum_range (fun i=>p.coeff i*(t^(i-j.val)*(i.choose j.val:ℝ))) 33]
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (show p.natDegree<33 by omega)]
  simp only [taylor_apply,sum_comp,mul_comp,pow_comp,C_comp,X_comp,finset_sum_coeff,coeff_C_mul,coeff_X_add_C_pow]

private theorem translate_top (p : ℝ[X]) (hp : p.natDegree=32) (t : ℝ) :
    (taylor t p).coeff 32=p.coeff 32 ∧ (taylor t p).coeff 31=p.coeff 31+32*t*p.coeff 32 := by
  have eq := congrFun (translate_coeffs t p hp.le) (31:Fin 33)
  change (taylor t p).coeff 31=∑ i : Fin 33, p.coeff i*(t^(i.val-31)*(i.val.choose 31:ℝ)) at eq
  rw [Fin.sum_univ_eq_sum_range (fun i=>p.coeff i*(t^(i-31)*(i.choose 31:ℝ))) 33,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_eq_zero (fun i hi => by
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)])] at eq
  refine ⟨by rw [←hp,coeff_taylor_natDegree,coeff_natDegree],?_⟩
  rw [eq]; norm_num; ring

private def firstThree (p : ℝ[X]) := C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2

/-- A universal real fivefold normalization. The translated polynomial
splits into a multiple of X⁵, a scalar multiple of the centroid quartic,
and a free polynomial of degree at most two. -/
theorem normalize (p : ℝ[X]) (hp : p.natDegree=32) :
    ∃ (t ℓ : ℝ) (r a : ℝ[X]), r.natDegree=32 ∧ X^5 ∣ r ∧ a.natDegree≤2 ∧
      taylor t p=r+C ℓ*(X+C (offset (coeffs r)))^4+a := by
  let g := offset (coeffs p)
  obtain ⟨t,root⟩ := normalizing_shift p hp g
  let f := taylor t p
  let ℓ := f.coeff 4
  let k : ℝ[X] := C ℓ*(X+C (t+g))^4
  let a := firstThree (f-k)
  let r := f-k-a
  have da : a.natDegree≤2 := by dsimp only [a,firstThree]; compute_degree!
  have dk : k.natDegree≤4 := by dsimp only [k]; compute_degree!
  have head (j : ℕ) (hj : 4<j) : r.coeff j=f.coeff j := by
    simp only [r,coeff_sub,coeff_eq_zero_of_natDegree_lt (dk.trans_lt hj),
      coeff_eq_zero_of_natDegree_lt (da.trans_lt (by omega : 2<j)),sub_zero]
  have df : f.natDegree=32 := (natDegree_taylor p t).trans hp
  have dr : r.natDegree=32 := by
    refine Nat.le_antisymm ?_ (le_natDegree_of_ne_zero (show r.coeff 32≠0 by rw [head 32 (by decide)]; exact top_ne _ df))
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans (max_le df.le (by omega))) (by omega))
  have off : offset (coeffs r)=t+g := by
    obtain ⟨d32,d31⟩ := translate_top p hp t
    change r.coeff 31/(32*r.coeff 32)=t+p.coeff 31/(32*p.coeff 32)
    rw [head 31 (by decide),head 32 (by decide),d31,d32]
    field_simp [top_ne p hp]
    ring
  refine ⟨t,ℓ,r,a,dr,?_,da,?_⟩
  · apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases lo : i<3
    · change (f-k-a).coeff i=0
      rw [coeff_sub]
      have ha : a.coeff i=(f-k).coeff i := by
        dsimp only [a,firstThree]
        simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
        interval_cases i <;> norm_num
      rw [ha,sub_self]
    · have hz := coeff_eq_zero_of_natDegree_lt (da.trans_lt (by omega : 2 < i))
      change (f-k-a).coeff i=0
      rw [coeff_sub,hz,sub_zero,coeff_sub]
      have k3 : k.coeff 3=ℓ*((t+g)*4) := by simp only [k,coeff_C_mul,coeff_X_add_C_pow]; norm_num
      have k4 : k.coeff 4=ℓ := by simp only [k,coeff_C_mul,coeff_X_add_C_pow]; norm_num
      have alt : i=3 ∨ i=4 := by omega
      rcases alt with rfl|rfl
      · rw [k3]; change f.coeff 3=4*(t+g)*ℓ at root; linear_combination root
      · rw [k4,sub_self]
  · rw [off]; change f=r+k+a; dsimp only [r]; abel

open private MultiplicationBudget.Degree32BLinear.Top
  MultiplicationBudget.Degree32BLinear.Top.mul MultiplicationBudget.Degree32BLinear.Top.small
  MultiplicationBudget.Degree32BLinear.top_quad from MatrixCertificates.Degree32BLinear

private abbrev Head (p : ℝ[X]) (n : ℕ) (v : ℝ) :=
  MultiplicationBudget.Degree32BLinear.Top p n ((n:ℝ)/4*v)

private theorem Head_deg {p : ℝ[X]} {n : ℕ} {v : ℝ} (h : Head p n v) : p.natDegree=n := by
  obtain ⟨_,d,_⟩ := h; exact d

private theorem Head_mul {p q : ℝ[X]} {m n : ℕ} {v : ℝ}
    (a : Head p m v) (b : Head q n v) : Head (p*q) (m+n) v := by
  have eq : ((m+n:ℕ):ℝ)/4*v=(m:ℝ)/4*v+(n:ℝ)/4*v := by push_cast; ring
  unfold Head; rw [eq]
  exact MultiplicationBudget.Degree32BLinear.Top.mul a b

private theorem Head_add {p q : ℝ[X]} {n : ℕ} {v : ℝ}
    (a : Head p n v) (k : ℝ) (low : q.natDegree<n-1) : Head (p+C k*q) n v :=
  MultiplicationBudget.Degree32BLinear.Top.small a k low

local macro "headrow" : tactic => `(tactic| repeat' first | assumption | apply Head_add _ _ (by omega))

private theorem finish_heads (z : Fin 35→ℝ) (a b c d e f : ℝ[X]) (v : ℝ) (da : a.natDegree≤2)
    (db : b.natDegree≤4) (dc : c.natDegree≤8) (dd : d.natDegree≤12) (de : e.natDegree≤24)
    (last : Head f 32 v) :
    let out := C (z 27)+C (z 28)*X+C (z 29)*a+C (z 30)*b+C (z 31)*c+C (z 32)*d+C (z 33)*e+C (z 34)*f
    out.coeff 32=z 34 ∧ out.coeff 31=z 34*(8*v) := by
  let r := C (z 27)+C (z 28)*X+C (z 29)*a+C (z 30)*b+C (z 31)*c+C (z 32)*d+C (z 33)*e
  have cap : r.natDegree≤24 := by
    have dx : (X:ℝ[X]).natDegree=1 := natDegree_X
    dsimp only [r]
    repeat' apply (natDegree_add_le ..).trans (max_le ?_ ?_)
    all_goals first | (apply (natDegree_C_mul_le ..).trans; omega) | simp
  obtain ⟨mon,deg,next⟩ := last
  have high : f.coeff 32=1 := by rw [← deg,coeff_natDegree,mon.leadingCoeff]
  have sub : f.coeff 31=8*v := by
    rw [nextCoeff_of_natDegree_pos (by omega),deg] at next
    change f.coeff 31=(32:ℝ)/4*v at next
    simpa only [show (32:ℝ)/4=8 by norm_num] using next
  change (r+_).coeff 32=_ ∧ (r+_).coeff 31=_
  simp [coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (cap.trans_lt (by decide : 24<32)),
    coeff_eq_zero_of_natDegree_lt (cap.trans_lt (by decide : 24<31)),high,sub]

/-- The degree-31 and degree-32 coefficients determine the cubic term
of the shared monic quartic register for all three actual schedules. -/
theorem wire_heads (s : Rank32.Shape) (z : Fin 35→ℝ) :
    let p := Rank32.wire s (fun i=>C (z i)) X
    p.coeff 32=z 34 ∧ p.coeff 31=z 34*(8*(z 0+z 1)) := by
  let a : ℝ[X] := X*X
  let b := (a+C (z 0)*X)*(a+C (z 1)*X)
  let c := (b+C (z 2)*X+C (z 3)*a)*(b+C (z 4)*X+C (z 5)*a)
  let d := (b+C (z 6)*X+C (z 7)*a)*(c+C (z 8)*X+C (z 9)*a+C (z 10)*b)
  let v := z 0+z 1
  have dx : (X:ℝ[X]).natDegree=1 := natDegree_X
  have da : a.natDegree=2 := by simp [a,←sq]
  have B : Head b 4 v := by
    have h := MultiplicationBudget.Degree32BLinear.Top.mul
      (MultiplicationBudget.Degree32BLinear.top_quad (z 0)) (MultiplicationBudget.Degree32BLinear.top_quad (z 1))
    change MultiplicationBudget.Degree32BLinear.Top b 4 v at h
    simpa only [Head,show ((4:ℕ):ℝ)/4*v=v by norm_num] using h
  have db := Head_deg B
  have Cc : Head c 8 v := by
    dsimp only [c]; apply Head_mul (m:=4) (n:=4) <;> headrow
  have dc := Head_deg Cc
  have D : Head d 12 v := by
    dsimp only [d]; apply Head_mul (m:=4) (n:=8) <;> headrow
  have dd := Head_deg D
  cases s with
  | square16 =>
    let e := (b+C (z 11)*X+C (z 12)*a)*(d+C (z 13)*X+C (z 14)*a+C (z 15)*b+C (z 16)*c)
    let f := (e+C (z 17)*X+C (z 18)*a+C (z 19)*b+C (z 20)*c+C (z 21)*d)*
      (e+C (z 22)*X+C (z 23)*a+C (z 24)*b+C (z 25)*c+C (z 26)*d)
    have E : Head e 16 v := by dsimp only [e]; apply Head_mul (m:=4) (n:=12) <;> headrow
    have de := Head_deg E
    have F : Head f 32 v := by dsimp only [f]; apply Head_mul (m:=16) (n:=16) <;> headrow
    exact finish_heads z a b c d e f v da.le db.le dc.le dd.le (by omega) F
  | product20 =>
    let e := (c+C (z 11)*X+C (z 12)*a+C (z 13)*b)*(d+C (z 14)*X+C (z 15)*a+C (z 16)*b+C (z 17)*c)
    let f := (d+C (z 18)*X+C (z 19)*a+C (z 20)*b+C (z 21)*c)*
      (e+C (z 22)*X+C (z 23)*a+C (z 24)*b+C (z 25)*c+C (z 26)*d)
    have E : Head e 20 v := by dsimp only [e]; apply Head_mul (m:=8) (n:=12) <;> headrow
    have de := Head_deg E
    have F : Head f 32 v := by dsimp only [f]; apply Head_mul (m:=12) (n:=20) <;> headrow
    exact finish_heads z a b c d e f v da.le db.le dc.le dd.le (by omega) F
  | product24 =>
    let e := (d+C (z 11)*X+C (z 12)*a+C (z 13)*b+C (z 14)*c)*
      (d+C (z 15)*X+C (z 16)*a+C (z 17)*b+C (z 18)*c)
    let f := (c+C (z 19)*X+C (z 20)*a+C (z 21)*b)*
      (e+C (z 22)*X+C (z 23)*a+C (z 24)*b+C (z 25)*c+C (z 26)*d)
    have E : Head e 24 v := by dsimp only [e]; apply Head_mul (m:=12) (n:=12) <;> headrow
    have de := Head_deg E
    have F : Head f 32 v := by dsimp only [f]; apply Head_mul (m:=8) (n:=24) <;> headrow
    exact finish_heads z a b c d e f v da.le db.le dc.le dd.le de.le F

/-- Values of the four readout corrections on the registers 1,X,X²,B₄. -/
private def readUpdate (z : Fin 35→ℝ) (u v w k : ℝ) (i : Fin 35) : ℝ :=
  if i=27 then z i+u else if i=28 then z i+v else if i=29 then z i+w else if i=30 then z i+k else z i

private theorem readIdentity (u v w k : ℝ) (a b c d e f g h : ℝ) (B C₈ D E F : ℝ[X]) :
    C (a+u)+C (b+v)*X+C (c+w)*(X*X)+C (d+k)*B+C e*C₈+C f*D+C g*E+C h*F =
    (C a+C b*X+C c*(X*X)+C d*B+C e*C₈+C f*D+C g*E+C h*F)+C u+C v*X+C w*X^2+C k*B := by
  simp only [map_add,add_mul,sq]; abel

/-- Restore the required quartic and quadratic directly in the output
readout of the same shape, using that approximant's own leading pair. -/
theorem add_centroid_quartic (s : Rank32.Shape) (z : Fin 35→ℝ) (ℓ : ℝ) (a : ℝ[X]) (ha : a.natDegree≤2)
    (lead : (Rank32.wire s (fun i=>C (z i)) X).coeff 32≠0) :
    let p := Rank32.wire s (fun i=>C (z i)) X
    ∃ z' : Fin 35→ℝ, Rank32.wire s (fun i=>C (z' i)) X = p+C ℓ*(X+C (offset (coeffs p)))^4+a := by
  let p := Rank32.wire s (fun i=>C (z i)) X
  let H := (z 0+z 1)/4
  let b := (X*X+C (z 0)*X)*(X*X+C (z 1)*X)
  have ⟨d32,d31⟩ := wire_heads s z
  have off : offset (coeffs p)=H := by
    change p.coeff 31/(32*p.coeff 32)=H
    rw [d31,d32]
    have ne : z 34≠0 := d32 ▸ lead
    dsimp only [H]; field_simp; ring
  have aform : a=firstThree a := by
    conv_lhs => rw [a.as_sum_range_C_mul_X_pow' (by omega : a.natDegree<3)]
    simp [firstThree,Finset.sum_range_succ]
  let b₀ := a.coeff 0+ℓ*H^4
  let b₁ := a.coeff 1+ℓ*4*H^3
  let b₂ := a.coeff 2+ℓ*(6*H^2-z 0*z 1)
  have shift : Rank32.wire s (fun i=>C (readUpdate z b₀ b₁ b₂ ℓ i)) X =
      p+C b₀+C b₁*X+C b₂*X^2+C ℓ*b := by
    cases s <;> exact readIdentity b₀ b₁ b₂ ℓ (z 27) (z 28) (z 29) (z 30) (z 31) (z 32) (z 33) (z 34) b _ _ _ _
  refine ⟨readUpdate z b₀ b₁ b₂ ℓ,?_⟩
  change _=p+C ℓ*(X+C (offset (coeffs p)))^4+a
  rw [shift,off]
  conv_rhs => rhs; rw [aform]
  have relation : C (z 0)+C (z 1) = (4:ℝ[X])*C H := by
    rw [←map_add,← map_ofNat (f:=C) 4,←map_mul]; congr 1; dsimp [H]; ring
  simp only [b₀,b₁,b₂,b,firstThree,map_add,map_mul,map_pow,map_sub,map_ofNat]
  linear_combination C ℓ*X^3*relation

private def corrected (ℓ : ℝ) (a : ℝ[X]) (v : Vec) (i : Fin 33) : ℝ :=
  v i+ℓ*((offset v)^(4-i.val)*(Nat.choose 4 i.val : ℝ))+a.coeff i

private theorem corrected_coeffs (r a : ℝ[X]) (ℓ : ℝ) :
    corrected ℓ a (coeffs r) = coeffs (r+C ℓ*(X+C (offset (coeffs r)))^4+a) := by
  funext i
  simp only [coeffs,corrected,coeff_add,coeff_C_mul,coeff_X_add_C_pow]

private def liftVec (t ℓ : ℝ) (a : ℝ[X]) (v : Vec) : Vec := translate (-t) (corrected ℓ a v)

private theorem lift_cont (t ℓ : ℝ) (a : ℝ[X]) (v : Vec) (hv : v 32≠0) : ContinuousAt (liftVec t ℓ a) v := by
  have trans : Continuous (translate (-t)) := by apply continuous_pi; intro i; unfold translate; fun_prop
  apply trans.continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  dsimp only [corrected,offset]
  have off : ContinuousAt (fun y : Vec=>y 31/(32*y 32)) v :=
    (continuous_apply (31:Fin 33)).continuousAt.div (continuous_const.mul (continuous_apply (32:Fin 33))).continuousAt
      (show (32:ℝ)*v 32≠0 from mul_ne_zero (by norm_num) hv)
  exact ((continuous_apply i).continuousAt.add (continuousAt_const.mul ((off.pow _).mul continuousAt_const))).add continuousAt_const

open private MultiplicationBudget.CubicTail.affine_input from MatrixCertificates.MultiplicationCubicTail

private theorem lift_outputs (t ℓ : ℝ) (a : ℝ[X]) (low : a.natDegree≤2) :
    liftVec t ℓ a '' Classify32.dominantOutputs ⊆ Upper.coefficientOutputs 32 := by
  rintro _ ⟨v,⟨lead,s,z,terms⟩,rfl⟩
  let p := Rank32.wire s (fun i=>C (z i)) X
  have ev : v=coeffs p := funext terms
  have nz : p.coeff 32≠0 := (terms (Fin.last 32)) ▸ lead
  obtain ⟨z',eq⟩ := add_centroid_quartic s z ℓ a low nz
  let q := Rank32.wire s (fun i=>C (z' i)) X
  change q=p+C ℓ*(X+C (offset (coeffs p)))^4+a at eq
  have dq := Rank32.wire_degree s z'
  have high : q.coeff 32≠0 := by
    rw [eq,coeff_add,coeff_add,coeff_C_mul,coeff_X_add_C_pow,
      coeff_eq_zero_of_natDegree_lt (low.trans_lt (by decide : 2<32))]
    simpa using nz
  have degree : q.natDegree=32 := Nat.le_antisymm dq (le_natDegree_of_ne_zero high)
  have extracted : Computes (inputs ℝ) 6 (taylor (-t) q) := by
    simpa only [taylor_apply,map_one,one_mul] using
      MultiplicationBudget.CubicTail.affine_input (Rank32.wire_computes s z') 1 (-t)
  refine ⟨taylor (-t) q,6,le_rfl,extracted,(natDegree_taylor q (-t)).trans degree,?_⟩
  have eqv : liftVec t ℓ a v=coeffs (taylor (-t) q) := by
    rw [liftVec,ev,corrected_coeffs,←eq,←translate_coeffs (-t) q degree.le]
  exact congrFun eqv

/-- The common root is prescribed at zero. Approximants remain in the union
of the three actual charts and may leave the fivefold-root subspace. -/
def FivefoldTest : Prop :=
  ∀ r : ℝ[X], r.natDegree=32 → X^5 ∣ r → coeffs r∈closure Classify32.dominantOutputs

private theorem covers_all (test : FivefoldTest) (p : ℝ[X]) (hp : p.natDegree=32) :
    coeffs p∈closure (Upper.coefficientOutputs 32) := by
  obtain ⟨t,ℓ,r,a,dr,five,da,norm⟩ := normalize p hp
  have nz : coeffs r 32≠0 := top_ne r dr
  have eq : liftVec t ℓ a (coeffs r)=coeffs p := by
    rw [liftVec,corrected_coeffs,←norm,←translate_coeffs _ _ (by simpa only [natDegree_taylor] using hp.le),
      taylor_taylor,neg_add_cancel,taylor_zero]
  rw [←eq]
  exact closure_mono (lift_outputs t ℓ a da) (mem_closure_image (lift_cont t ℓ a _ nz) (test r dr five))

theorem six_dense_iff_fivefold : SixDenseAt 32 ↔ FivefoldTest := by
  constructor
  · intro den r dr _
    exact Classify32.six_dense_iff_three_charts.mp den _ (top_ne r dr)
  · intro test v lead
    let p := Degree30.readPoly (List.ofFn v)
    have co (i : Fin 33) : p.coeff i=v i := by
      change (Degree30.readPoly (List.ofFn v)).coeff i=_
      rw [Degree30.read_coeff,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt)]
      simp only [Option.getD_some,List.getElem_ofFn]
    have deg : p.natDegree=32 := by
      apply Nat.le_antisymm
      · apply natDegree_le_iff_coeff_eq_zero.mpr
        intro i hi
        change (Degree30.readPoly (List.ofFn v)).coeff i=0
        rw [Degree30.read_coeff,List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]; rfl
      · exact le_natDegree_of_ne_zero ((co (Fin.last 32)) ▸ lead)
    rw [←show coeffs p=v from funext co]
    exact covers_all test p deg

theorem dSix_eq_32_iff_fivefold : dSix=32 ↔ FivefoldTest :=
  dSix_eq_thirty_two_iff.trans six_dense_iff_fivefold

/-- A negative decision is equivalent to one fivefold-root target outside
the ambient closure of the three chart images. -/
theorem dSix_eq_30_iff_fivefold_miss : dSix=30 ↔
    ∃ r : ℝ[X], r.natDegree=32 ∧ X^5 ∣ r ∧ coeffs r∉closure Classify32.dominantOutputs := by
  rw [show dSix=30 ↔ ¬dSix=32 by rcases dSix_eq_thirty_or_thirty_two with h|h <;> omega,
    dSix_eq_32_iff_fivefold,FivefoldTest]
  push_neg
  rfl

#print axioms dSix_eq_30_iff_fivefold_miss
#print axioms wire_heads
#print axioms add_centroid_quartic
#print axioms six_dense_iff_fivefold
#print axioms dSix_eq_32_iff_fivefold
#print axioms normalize
end
end MultiplicationBudget.Fivefold
