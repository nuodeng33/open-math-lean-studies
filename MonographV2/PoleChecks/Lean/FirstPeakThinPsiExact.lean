import FirstPeakThinPsiTable
import FirstPeakTransport
import SixthBranchTransform
import FirstPeakLayerPull
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Roots

/-! Two independent identities modulo the tenth power of the formal physical scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 19400000
set_option maxRecDepth 64000
variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R)

def data : RowInput R :=
  ⟨a.read x,b.read x,d.read x,f.read x,g.read x,0,0,0,0,0,0⟩

def labels (i : Fin 31) := (y i.val).read x
def sample := trial (NormalB.target (labels x)) (data x) (p.read x)

def error (mode : Bool) :=
  if mode then (sample x).H-hForm.read x else
    (sample x).J+algebraMap ℚ R (1/2)*(p.read x)+3*d.read x*(sample x).H-psiForm.read x

variable [Nontrivial R] (hx : x 0^(9+1)=0)
include hx

theorem target : poly x Y=NormalB.target (labels x) := by
  rw [←NormalB.centered_series (centered x (by decide) topY)]
  apply congrArg NormalB.target
  funext i
  rw [OrderedB.values,←slot_read,labels]
  exact Expr.eq_of_agrees x hx (List.all_eq_true.mp labels_ok i.val (List.mem_range.mpr i.isLt))

theorem v_eq : vOf (poly x Y) (poly x T)=poly x V := by
  rw [vOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).1]

theorem w_eq : wOf (poly x Y) (poly x T)=poly x W := by
  rw [wOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).1]

theorem readL (j : ℕ) : (L j).read x=(lOf (poly x Y) (poly x T)).coeff j := by
  rw [lOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).2]
  exact value_diff x hx _ okV okW j

theorem readP (j : ℕ) : (P j).read x=(pOf (poly x Y) (poly x T)).coeff j := by
  rw [pOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).2]
  exact value_diff x hx _ okT okV j

theorem prefix_eq : prefixT (poly x Y) (data x) (p.read x)=poly x T := by
  have z (q : Expr) (u : Expr.agrees 9 q nul=true) : q.read x=0 := Expr.eq_of_agrees x hx u
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 9 (slot T 10) a=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 9 (slot T 9) b=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 9 (slot T 8) d=true)
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 9 (L 6) f=true)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 9 (L 5) g=true)
  · rw [←readP x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 9 (P 11) p=true)
  · rw [←readP x hx];exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,v_eq x hx,←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel :
      Expr.agrees 9 (P 9) (slot V 6*p)=true)

theorem h_val : H.read x=(sample x).H := by
  rw [sample,←target x hx,trial,prefix_eq x hx]
  simp only [H,Expr.read_add,Expr.read_sub,Expr.read_mul,num_read,map_ofNat,slot_read,
    ←v_eq x hx,←w_eq x hx]
  rfl

theorem j_val : J.read x=(sample x).J := by
  rw [sample,←target x hx,trial,prefix_eq x hx]
  simp only [J,Expr.read_sub,Expr.read_mul,readL x hx,slot_read,←w_eq x hx]
  rfl

theorem vanish (mode : Bool) : error x mode=0 := by
  rw [error,←h_val x hx,←j_val x hx]
  split
  · exact sub_eq_zero.mpr (Expr.eq_of_agrees x hx h_ok)
  have t := Expr.eq_of_agrees x hx psi_ok
  rw [psi,Expr.read_add,Expr.read_add,Expr.read_mul,Expr.read_mul,Expr.read_mul,
    num_read,num_read,map_ofNat] at t
  exact sub_eq_zero.mpr t

#print axioms target
#print axioms prefix_eq
#print axioms vanish
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High

/-! Dilation recovers the full characteristic-zero identities from the nine-term calculation. Cancellation uses polynomial coefficients and does not assume any size bound on the target. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 19400000
set_option maxRecDepth 64000
open FiniteLayer
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

theorem natural [Nontrivial A] (φ : A →ₐ[ℚ] B) (v : ℕ → A) (mode : Bool) :
    φ (error v mode)=error (φ ∘ v) mode := by
  let f := φ.toRingHom
  let D := sample v
  have hy : Centered D.Y 32 := NormalB.target_top _
  have ht : Centered D.T 12 := prefix_top _ _ _
  have y0 : φ.toRingHom ∘ labels v=labels (φ ∘ v) := funext fun i => expr_map φ v _
  have w0 : mapInput φ (data v)=data (φ ∘ v) := by
    simp only [mapInput,data,expr_map,map_zero]
  have e : sample (φ ∘ v)=D.transport f := by
    have m := trial_map φ (NormalB.target_top (labels v)) (data v) (p.read v)
    rw [w0,expr_map,NormalB.target_map,y0] at m
    exact m.symm
  have h0 : (D.transport f).H=φ D.H := (actual_h_map f hy ht).symm
  have j0 : (D.transport f).J=φ D.J := by
    change _=f D.J
    simp only [Division.J,Division.k,Division.l,Division.l' f hy ht,Division.w f hy ht,
      coeff_map,map_sub,map_mul]
    rfl
  rw [error,error,e,h0,j0]
  simp only [apply_ite φ,map_add,map_mul,map_sub,map_ofNat,φ.commutes,expr_map,D]

variable {K : Type} [Field K] [CharZero K]
def put (x : ℕ → K) (t : K) (i : ℕ) := if i=0 then t else x i

theorem symbol (x : ℕ → K) (t : K) (i j : ℕ) (hi : i<42) (hj : j<64) :
    (sym i j).read (put x t)=t^j*x (i+1) := by
  change value _ (atom i j)=_
  rw [value_atom _ hi hj]
  simp [put]

theorem label_value (x : ℕ → K) (t : K) (i : Fin 31) :
    labels (put x t) i=t^(32-i.val)*x (7+i.val) := by
  rw [labels,y,symbol _ _ _ _ (by omega) (by omega),show 6+i.val+1=7+i.val by omega]

theorem target_scale (x : ℕ → K) (t : K) (n : t≠0) :
    NormalB.target (labels (put x t))=scale t 32 (NormalB.target (labels (put x 1))) := by
  have h := Dilation.centered n (NormalB.target_top (labels (put x 1))) (by decide)
  rw [←NormalB.centered_series h]
  apply congrArg NormalB.target
  funext i
  rw [OrderedB.values,exact_slot n 32 i.val (by omega),NormalB.target,coeff_add,coeff_X_pow,
    NormalB.series_get,ite_eq_right (by omega),zero_add,label_value,label_value,one_pow,one_mul]

theorem input_scale (x : ℕ → K) (t : K) : data (put x t)=scaledInputs t (data (put x 1)) := by
  have a0 (z : K) : data (put x z)=
      ⟨z^2*((3*x 37-x 1)/8),z^3*((3*x 36-x 2)/8),z^4*x 3,z^6*x 4,z^7*x 5,0,0,0,0,0,0⟩ := by
    simp only [data,a,b,k,l,y,d,f,g,Expr.read_mul,Expr.read_sub,num_read,
      symbol x z 0 2 (by decide) (by decide),symbol x z 1 3 (by decide) (by decide),
      symbol x z 2 4 (by decide) (by decide),symbol x z 3 6 (by decide) (by decide),
      symbol x z 4 7 (by decide) (by decide),
      symbol x z (6+30) (32-30) (by decide) (by decide),
      symbol x z (6+29) (32-29) (by decide) (by decide)]
    norm_num
    constructor <;> ring
  rw [a0,a0]
  simp [scaledInputs]

theorem sample_scale (x : ℕ → K) (t : K) (n : t≠0) :
    sample (put x t)=stretch t (sample (put x 1)) := by
  have pp : p.read (put x t)=t^9*p.read (put x 1) := by
    rw [p,symbol _ _ _ _ (by decide) (by decide),symbol _ _ _ _ (by decide) (by decide),
      one_pow,one_mul]
  rw [sample,sample,trial,trial,target_scale x t n,input_scale,pp,
    section_prefix n (NormalB.target_top _) (data (put x 1))]
  rfl
theorem forms (x : ℕ → K) (t : K) :
    hForm.read (put x t)=t^5*hForm.read (put x 1) ∧
      psiForm.read (put x t)=t^9*psiForm.read (put x 1) := by
  have f (z : K) (i : ℕ) (h : i<31) :
      (y i).read (put x z)=z^(32-i)*x (7+i) := label_value _ _ ⟨i,h⟩
  simp only [hForm,psiForm,Expr.read_add,Expr.read_sub,Expr.read_mul,num_read,
    f _ 23 (by decide),f _ 25 (by decide),f _ 26 (by decide),f _ 27 (by decide),f _ 28 (by decide),f _ 29 (by decide),f _ 30 (by decide),
    k,l,symbol _ _ 0 2 (by decide) (by decide),symbol _ _ 1 3 (by decide) (by decide)]
  constructor <;> norm_num <;> ring

def weight (mode : Bool) := if mode then 5 else 9

theorem homogeneous (x : ℕ → K) (t : K) (n : t≠0) (mode : Bool) :
    error (put x t) mode=t^weight mode*error (put x 1) mode := by
  let D := sample (put x 1)
  have h : Dilation.Good D := ⟨NormalB.target_top _,prefix_top _ _ _⟩
  have h0 : (stretch t D).H=t^5*D.H := fifth n h.y h.t
  have p0 : p.read (put x t)=t^9*p.read (put x 1) := by
    rw [p,symbol _ _ _ _ (by decide) (by decide),symbol _ _ _ _ (by decide) (by decide),
      one_pow,one_mul]
  have d0 : d.read (put x t)=t^4*d.read (put x 1) := by
    rw [d,symbol _ _ _ _ (by decide) (by decide),symbol _ _ _ _ (by decide) (by decide),
      one_pow,one_mul]
  rw [error,error,sample_scale _ _ n,h0,J_scale n h,p0,d0,(forms x t).1,(forms x t).2]
  unfold D
  cases mode <;> simp only [weight,Bool.false_eq_true,ite_false,ite_true] <;> ring

def variableAt (x : ℕ → K) (i : ℕ) : K[X] := if i=0 then X else C (x i)

theorem identity (x : ℕ → K) (mode : Bool) : error (put x 1) mode=0 := by
  let P := error (variableAt x) mode
  have eq (t : K) : P.eval t=error (put x t) mode := by
    let f := rat (evalRingHom t)
    have h : f ∘ variableAt x=put x t := by
      funext i
      change (variableAt x i).eval t=_
      by_cases h : i=0 <;> simp [put,variableAt,h]
    exact (natural f (variableAt x) mode).trans (congrArg (fun v => error v mode) h)
  have e : P=X^weight mode*C (error (put x 1) mode) := by
    apply mul_left_cancel₀ (X_ne_zero : (X:K[X])≠0)
    apply Polynomial.funext
    intro t
    rw [eval_mul,eval_mul,eval_mul,eval_X,eval_pow,eval_X,eval_C,eq]
    by_cases u : t=0
    · rw [u,zero_mul,zero_mul]
    rw [homogeneous x t u]
  let I : Ideal K[X] := Ideal.span {X^10}
  let φ : K[X] →ₐ[ℚ] K[X] ⧸ I := Ideal.Quotient.mkₐ ℚ I
  have ker (r : K[X]) : φ r=0 ↔ X^10 ∣ r := Ideal.Quotient.eq_zero_iff_dvd _ _
  have nz : φ 1≠0 := by
    intro q
    have k := X_pow_dvd_iff.mp ((ker 1).mp q) 0 (by decide)
    simp at k
  let _ : Nontrivial (K[X] ⧸ I) := ⟨⟨φ 1,0,nz⟩⟩
  have h : φ P=0 := by
    rw [show P=error (variableAt x) mode from rfl,natural]
    apply vanish
    change φ X^(9+1)=0
    rw [←map_pow]
    exact (ker _).mpr dvd_rfl
  have f := X_pow_dvd_iff.mp ((ker P).mp h) (weight mode) (by cases mode <;> decide)
  rw [e,coeff_mul_C,coeff_X_pow_self,one_mul] at f
  exact f

#print axioms natural
#print axioms sample_scale
#print axioms forms
#print axioms homogeneous
#print axioms identity
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High
