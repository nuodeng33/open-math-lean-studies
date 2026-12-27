import FirstPeakThinPsiExact
import FirstPeakLive

/-! Specialize the two homogeneous identities to the measured independent prefix. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 19400000
set_option maxRecDepth 64000
variable {K : Type} [Field K] [CharZero K]

def psiTerm (Y : K[X]) (k l : K) : K :=
  (algebraMap ℚ K (25/1024))*k*k*k*l+
  (algebraMap ℚ K (5/128))*l*l*l+
  (algebraMap ℚ K (1/2))*Y.coeff 23+
  (algebraMap ℚ K (1/8))*k*Y.coeff 25+
  (algebraMap ℚ K (1/8))*l*Y.coeff 26+
  (algebraMap ℚ K (3/128))*k*k*Y.coeff 27+
  (algebraMap ℚ K (45/64))*k*l*Y.coeff 28+
  (algebraMap ℚ K (-5/1024))*k*k*k*Y.coeff 29+
  (algebraMap ℚ K (-3/8))*Y.coeff 26*Y.coeff 29+
  (algebraMap ℚ K (-7/64))*k*Y.coeff 28*Y.coeff 29+
  (algebraMap ℚ K (-7/128))*l*Y.coeff 29*Y.coeff 29+
  (algebraMap ℚ K (7/64))*Y.coeff 29*Y.coeff 29*Y.coeff 29+
  (algebraMap ℚ K (-75/1024))*k*k*l*Y.coeff 30+
  (algebraMap ℚ K (-3/8))*Y.coeff 25*Y.coeff 30+
  (algebraMap ℚ K (-9/64))*k*Y.coeff 27*Y.coeff 30+
  (algebraMap ℚ K (-7/64))*l*Y.coeff 28*Y.coeff 30+
  (algebraMap ℚ K (-21/1024))*k*k*Y.coeff 29*Y.coeff 30+
  (algebraMap ℚ K (21/64))*Y.coeff 28*Y.coeff 29*Y.coeff 30+
  (algebraMap ℚ K (-225/1024))*k*l*Y.coeff 30*Y.coeff 30+
  (algebraMap ℚ K (27/128))*Y.coeff 27*Y.coeff 30*Y.coeff 30+
  (algebraMap ℚ K (133/1024))*k*Y.coeff 29*Y.coeff 30*Y.coeff 30+
  (algebraMap ℚ K (35/1024))*l*Y.coeff 30*Y.coeff 30*Y.coeff 30+
  (algebraMap ℚ K (-203/1024))*Y.coeff 29*Y.coeff 30*Y.coeff 30*Y.coeff 30

def word (Y : K[X]) (w : RowInput K) : ℕ → K
  | 0 => 1
  | 1 => 3*Y.coeff 30-8*w.a
  | 2 => 3*Y.coeff 29-8*w.b
  | 3 => w.d
  | 4 => w.f
  | 5 => w.g
  | 6 => entry Y w
  | i+7 => Y.coeff i

theorem actual {Y0 : K[X]} (hy : Centered Y0 32) (w : RowInput K) :
    let c := 3*Y0.coeff 30-8*w.a
    let r := 3*Y0.coeff 29-8*w.b
    let h := hOf Y0 (sectionT Y0 w)
    24*h=15*c*r+8*Y0.coeff 27-7*Y0.coeff 29*Y0.coeff 30 ∧
      Constant.J Y0 w+entry Y0 w/2+3*w.d*h=psiTerm Y0 c r := by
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
  have j0 : (sample v).J=Constant.J Y0 w := by
    rw [sample,yt,dat,p0,trial,original_prefix hy];rfl
  have a1 : (sample v).H=hForm.read v := sub_eq_zero.mp (identity x true)
  have b1 : (sample v).J+algebraMap ℚ K (1/2)*p.read v+3*d.read v*(sample v).H=psiForm.read v :=
    sub_eq_zero.mp (identity x false)
  rw [j0,hi,p0,d0] at b1
  rw [hi] at a1
  dsimp only
  constructor
  · simp only [hForm,Expr.read_mul,Expr.read_add,Expr.read_sub,num_read,k0,l0,
      y0 27 (by decide),y0 29 (by decide),y0 30 (by decide)] at a1
    norm_num at a1
    change 24*hOf Y0 (sectionT Y0 w)=15*c*r+8*Y0.coeff 27-7*Y0.coeff 29*Y0.coeff 30
    linear_combination 24*a1
  have e0 : algebraMap ℚ K (1/2)*entry Y0 w=entry Y0 w/2 := by norm_num;ring
  rw [e0] at b1
  simp only [psiForm,Expr.read_mul,Expr.read_add,num_read,k0,l0,
    y0 23 (by decide),y0 25 (by decide),y0 26 (by decide),y0 27 (by decide),y0 28 (by decide),y0 29 (by decide),y0 30 (by decide)] at b1
  exact b1

#print axioms actual
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.High
