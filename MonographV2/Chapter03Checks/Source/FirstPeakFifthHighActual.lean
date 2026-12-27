import FirstPeakThinPsiExact
import FirstPeakFifthHighTable
import FirstPeakThinPsiActual

/-! Read the second reciprocal coefficient at the physical degree of the third corrected projection. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 19400000
set_option maxRecDepth 64000
variable {R : Type} [CommRing R]
def second (a : Division R) (i : ℕ) :=
  (shiftR2 (a.Y/ₘa.T) a.V (wbar a.V a.W)).coeff i
def third (a : Division R) := second a 3-a.k*second a 5-a.l*second a 6
variable [Algebra ℚ R] (v : ℕ → R) [Nontrivial R] (hv : v 0^(9+1)=0)
def residueTerm (v : ℕ → R) := third (sample v)+5*d.read v*(sample v).H-corrected.read v
include hv

theorem colT : poly v T=(sample v).T := by rw [sample,←target v hv,trial,prefix_eq v hv];rfl

theorem colV : poly v V=(sample v).V := by
  rw [←v_eq v hv,colT v hv,target v hv];rfl

theorem colW : poly v W=(sample v).W := by
  rw [←w_eq v hv,colT v hv,target v hv];rfl

theorem colM : poly v M=(sample v).Y/ₘ(sample v).T := by
  rw [←(division v hv (by decide) topT okT okM div0).1,colT v hv,target v hv]
  rfl

theorem colU : poly v W1=wbar (sample v).V (sample v).W := by
  have ho : value v [(0,1)]=1 := (value_const v 1).trans (map_one _)
  have hz : value v []=0 := rfl
  have e := Expr.eq_of_agrees v hv (by decide +kernel :
    Expr.agrees 9 (slot V 6-slot W 2) (slot W1 2)=true)
  have f := Expr.eq_of_agrees v hv (by decide +kernel :
    Expr.agrees 9 (slot V 5-slot W 1) (slot W1 1)=true)
  simp only [Expr.read_sub,slot_read] at e f
  rw [←colV v hv,←colW v hv,wbar,e,f,←slot_read,←slot_read,value1,value2]
  simp only [Expr.read,poly,W1,List.map_cons,List.map_nil,slotPoly,hz,ho,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

theorem col2 (j : ℕ) : (F2 j).read v=
    (shiftR2 ((sample v).Y/ₘ(sample v).T) (sample v).V (wbar (sample v).V (sample v).W)).coeff j := by
  have a : (sample v).V=poly v V := (colV v hv).symm
  rw [←colU v hv,←colM v hv,a,shiftR2,shiftH1,shiftH0,
    (division v hv (by decide) topV okV okHH0 div3).1,
    ←product_eq v hv okW1 okHH0,←show YY1=product 9 W1 HH0 from rfl,(division v hv (by decide) topV okV okHH1 div4).1,
    ←product_eq v hv okW1 okHH1,←show YY2=product 9 W1 HH1 from rfl,(division v hv (by decide) topV okV okHH2 div5).2]
  exact value_diff v hv _ okV okHH2 _

theorem vanished : residueTerm v=0 := by
  have t := Expr.eq_of_agrees v hv combo_ok
  simp only [combo,Expr.read_add,Expr.read_sub,Expr.read_mul,num_read,map_ofNat,h_val v hv,
    col2 v hv,slot_read,colW v hv] at t
  exact sub_eq_zero.mpr t

#print axioms colU
#print axioms col2
#print axioms vanished
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High

/-! An exact formula follows from the homogeneous degree of the second reciprocal projection. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 19400000
set_option maxRecDepth 64000
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
theorem third_map [Nontrivial A] (φ : A →ₐ[ℚ] B) (v : ℕ → A) :
    φ (residueTerm v)=residueTerm (φ ∘ v) := by
  let f := φ.toRingHom
  let D := sample v
  have hy : Centered D.Y 32 := NormalB.target_top _
  have ht : Centered D.T 12 := prefix_top _ _ _
  have y0 : φ.toRingHom ∘ labels v=labels (φ ∘ v) := funext fun i => FiniteLayer.expr_map φ v (y i.val)
  have w0 : mapInput φ (data v)=data (φ ∘ v) := by
    simp only [mapInput,data,FiniteLayer.expr_map,map_zero]
  have e : sample (φ ∘ v)=D.transport f := by
    have m := trial_map φ (NormalB.target_top (labels v)) (data v) (p.read v)
    rw [w0,FiniteLayer.expr_map,NormalB.target_map,y0] at m
    exact m.symm
  have h0 : (D.transport f).H=φ D.H := (actual_h_map f hy ht).symm
  have u : wbar (D.V.map f) (D.W.map f)=(wbar D.V D.W).map f := by
    simp [wbar,coeff_map]
  have hv : Centered D.V 8 := v_top hy ht
  have m := (Division.shift_map f hv (D.Y/ₘD.T) (wbar D.V D.W)).2.2.1
  have r (i : ℕ) : second (D.transport f) i=φ (second D i) := by
    rw [second,show (D.transport f).Y=D.Y.map f from rfl,
      show (D.transport f).T=D.T.map f from rfl,←map_divByMonic _ ht.monic,
      Division.v f ht,Division.w f hy ht,u,m,coeff_map]
    rfl
  have s : third (D.transport f)=φ (third D) := by
    simp only [third,r,Division.k,Division.l,Division.w f hy ht,coeff_map,map_sub,map_mul]
    rfl
  rw [residueTerm,residueTerm,e,h0,s]
  simp only [map_add,map_mul,map_sub,map_ofNat,FiniteLayer.expr_map,D]

variable {K : Type} [Field K] [CharZero K]
theorem full_scale (x : ℕ → K) (t : K) :
    corrected.read (put x t)=t^9*corrected.read (put x 1) := by
  have f0 (z : K) (i : ℕ) (h : i<31) :
      (y i).read (put x z)=z^(32-i)*x (7+i) := label_value _ _ ⟨i,h⟩
  simp only [corrected,Expr.read_add,Expr.read_mul,num_read,f0 _ 25 (by decide),f0 _ 26 (by decide),
    f0 _ 27 (by decide),f0 _ 28 (by decide),f0 _ 29 (by decide),f0 _ 30 (by decide),
    k,l,d,f,g,symbol _ _ 0 2 (by decide) (by decide),symbol _ _ 1 3 (by decide) (by decide),
    symbol _ _ 2 4 (by decide) (by decide),symbol _ _ 3 6 (by decide) (by decide),
    symbol _ _ 4 7 (by decide) (by decide)]
  norm_num
  ring

theorem corrected_scale (x : ℕ → K) (t : K) (n : t≠0) :
    residueTerm (put x t)=t^9*residueTerm (put x 1) := by
  let D := sample (put x 1)
  have h : Dilation.Good D := ⟨NormalB.target_top _,prefix_top _ _ _⟩
  have h0 : (stretch t D).H=t^5*D.H := fifth n h.y h.t
  have hv : Centered D.V 8 := v_top h.y h.t
  have divT : scale t 32 D.Y /ₘ scale t 12 D.T = scale t 20 (D.Y /ₘ D.T) :=
    (Dilation.division n h.t (by decide) 20 D.Y).1
  have u := (shifts n hv (D.Y/ₘD.T) (wbar D.V D.W)).2.2.1
  have s (i : ℕ) (hi : i≤12) : second (stretch t D) i=t^(12-i)*second D i := by
    rw [second,show (stretch t D).Y=scale t 32 D.Y from rfl,
      show (stretch t D).T=scale t 12 D.T from rfl,divT,
      v_scale n h,w_scale n h,wbar_scale n,u,exact_slot n 12 i hi]
    rfl
  have m : third (stretch t D)=t^9*third D := by
    rw [third,s 3 (by decide),s 5 (by decide),s 6 (by decide),
      Division.k,Division.l,w_scale n h,exact_slot n 4 2 (by decide),exact_slot n 4 1 (by decide)]
    unfold third Division.k Division.l
    ring
  have d0 : d.read (put x t)=t^4*d.read (put x 1) := by
    rw [d,symbol _ _ _ _ (by decide) (by decide),symbol _ _ _ _ (by decide) (by decide),
      one_pow,one_mul]
  rw [residueTerm,residueTerm,sample_scale _ _ n,h0,m,d0,full_scale x t]
  unfold D
  ring

theorem corrected_identity (x : ℕ → K) : residueTerm (put x 1)=0 := by
  let P := residueTerm (variableAt x)
  have eq (t : K) : P.eval t=residueTerm (put x t) := by
    let f := rat (evalRingHom t)
    have h : f ∘ variableAt x=put x t := by
      funext i
      change (variableAt x i).eval t=_
      by_cases h : i=0 <;> simp [put,variableAt,h]
    exact (third_map f (variableAt x)).trans (congrArg (fun v => residueTerm v) h)
  have e : P=X^9*C (residueTerm (put x 1)) := by
    apply mul_left_cancel₀ (X_ne_zero : (X:K[X])≠0)
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_mul,eval_mul,eval_X,eval_pow,eval_X,eval_C,eq]
    by_cases u : t=0
    · rw [u,zero_mul,zero_mul]
    rw [corrected_scale x t u]
  let I : Ideal K[X] := Ideal.span {X^10}
  let φ : K[X] →ₐ[ℚ] K[X] ⧸ I := Ideal.Quotient.mkₐ ℚ I
  have ker (r : K[X]) : φ r=0 ↔ X^10 ∣ r := Ideal.Quotient.eq_zero_iff_dvd _ _
  have nz : φ 1≠0 := by
    intro q
    have k := X_pow_dvd_iff.mp ((ker 1).mp q) 0 (by decide)
    simp at k
  let _ : Nontrivial (K[X] ⧸ I) := ⟨⟨φ 1,0,nz⟩⟩
  have h : φ P=0 := by
    rw [show P=residueTerm (variableAt x) from rfl,third_map]
    apply vanished
    change φ X^(9+1)=0
    rw [←map_pow]
    exact (ker _).mpr dvd_rfl
  have f := X_pow_dvd_iff.mp ((ker P).mp h) (9) (by decide)
  rw [e,coeff_mul_C,coeff_X_pow_self,one_mul] at f
  exact f

#print axioms third_map
#print axioms full_scale
#print axioms corrected_scale
#print axioms corrected_identity
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High

/-! The free prefix is read from the actual section. No equation is required for the lower shifts. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 19400000
set_option maxRecDepth 64000
variable {K : Type} [Field K] [CharZero K]
def secondTerm (Y : K[X]) (k l d f g : K) : K :=
  (algebraMap ℚ K (-35/192))*k*k*k*l+
  (algebraMap ℚ K (-5/16))*l*l*l+
  (algebraMap ℚ K (10))*k*l*d+
  (algebraMap ℚ K (5/3))*l*f+
  (algebraMap ℚ K (5/3))*k*g+
  (algebraMap ℚ K (-1/3))*k*Y.coeff 25+
  (algebraMap ℚ K (-1/3))*l*Y.coeff 26+
  (algebraMap ℚ K (-1/12))*k*k*Y.coeff 27+
  (algebraMap ℚ K (-5/2))*k*l*Y.coeff 28+
  (algebraMap ℚ K (2/3))*Y.coeff 27*Y.coeff 28+
  (algebraMap ℚ K (5/128))*k*k*k*Y.coeff 29+
  (algebraMap ℚ K (7/24))*k*Y.coeff 28*Y.coeff 29+
  (algebraMap ℚ K (7/48))*l*Y.coeff 29*Y.coeff 29+
  (algebraMap ℚ K (35/128))*k*k*l*Y.coeff 30+
  (algebraMap ℚ K (5/24))*k*Y.coeff 27*Y.coeff 30+
  (algebraMap ℚ K (7/24))*l*Y.coeff 28*Y.coeff 30+
  (algebraMap ℚ K (7/96))*k*k*Y.coeff 29*Y.coeff 30+
  (algebraMap ℚ K (-7/12))*Y.coeff 28*Y.coeff 29*Y.coeff 30+
  (algebraMap ℚ K (25/32))*k*l*Y.coeff 30*Y.coeff 30+
  (algebraMap ℚ K (-5/24))*Y.coeff 27*Y.coeff 30*Y.coeff 30+
  (algebraMap ℚ K (-77/384))*k*Y.coeff 29*Y.coeff 30*Y.coeff 30+
  (algebraMap ℚ K (-35/384))*l*Y.coeff 30*Y.coeff 30*Y.coeff 30+
  (algebraMap ℚ K (35/192))*Y.coeff 29*Y.coeff 30*Y.coeff 30*Y.coeff 30

theorem actual_second {Y0 : K[X]} (hy : Centered Y0 32) (w : RowInput K) :
    let T0 := sectionT Y0 w
    let D := Source.input Y0 T0 w (entry Y0 w)
    let c := 3*Y0.coeff 30-8*w.a
    let r := 3*Y0.coeff 29-8*w.b
    third D+5*w.d*hOf Y0 T0=secondTerm Y0 c r w.d w.f w.g := by
  let x := word Y0 w
  let v := put x 1
  let c := 3*Y0.coeff 30-8*w.a
  let r := 3*Y0.coeff 29-8*w.b
  have y0 (i : ℕ) (hi : i<31) : (y i).read v=Y0.coeff i := by
    change labels (put x 1) ⟨i,hi⟩=_
    rw [label_value,one_pow,one_mul]
    change x (7+i)=_
    rw [Nat.add_comm]
    rfl
  have yt : NormalB.target (labels v)=Y0 := by
    refine Eq.trans ?_ (NormalB.centered_series hy)
    apply congrArg NormalB.target
    funext i
    exact y0 i i.isLt
  have k0 : k.read v=c := by rw [k,symbol _ _ _ _ (by decide) (by decide),one_pow,one_mul];rfl
  have l0 : l.read v=r := by rw [l,symbol _ _ _ _ (by decide) (by decide),one_pow,one_mul];rfl
  have d0 : d.read v=w.d := by rw [d,symbol _ _ _ _ (by decide) (by decide),one_pow,one_mul];rfl
  have p0 : p.read v=entry Y0 w := by rw [p,symbol _ _ _ _ (by decide) (by decide),one_pow,one_mul];rfl
  have a0 : a.read v=w.a := by
    rw [a,Expr.read_mul,Expr.read_sub,Expr.read_mul,num_read,num_read,y0 30 (by decide),k0]
    norm_num [c]
    ring
  have b0 : b.read v=w.b := by
    rw [b,Expr.read_mul,Expr.read_sub,Expr.read_mul,num_read,num_read,y0 29 (by decide),l0]
    norm_num [r]
    ring
  have dat : data v=stub w 0 0 0 0 := by
    rw [data,a0,b0,d0,f,g,symbol _ _ _ _ (by decide) (by decide),
      symbol _ _ _ _ (by decide) (by decide),one_pow,one_pow,one_mul,one_mul]
    rfl
  have hi : (sample v).H=hOf Y0 (sectionT Y0 w) := by
    rw [sample,yt,dat,p0,trial,original_prefix hy];rfl
  have a1 : third (sample v)+5*d.read v*(sample v).H=corrected.read v :=
    sub_eq_zero.mp (corrected_identity x)
  have f0 : f.read v=w.f := by rw [f,symbol _ _ _ _ (by decide) (by decide),one_pow,one_mul];rfl
  have g0 : g.read v=w.g := by rw [g,symbol _ _ _ _ (by decide) (by decide),one_pow,one_mul];rfl
  rw [hi,d0,sample,yt,dat,p0,trial,original_prefix hy] at a1
  simp only [corrected,Expr.read_mul,Expr.read_add,num_read,k0,l0,d0,f0,g0,
    y0 25 (by decide),y0 26 (by decide),y0 27 (by decide),y0 28 (by decide),
    y0 29 (by decide),y0 30 (by decide)] at a1
  exact a1

#print axioms actual_second
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High
