import SecondPoleLinkJetDivideA
import SecondPoleLinkJetDivideB
import SecondPoleLinkJetDivideC

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 560000
set_option maxRecDepth 24000

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetDivide (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T

variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

/-- The three divided rows before selection. The mixed row is
multiplied by eight, leaving the h1*d term separate. -/
def jetDivided (Y : R[X]) (w : RowInput R) (x d : R) : R × R × R :=
  let Z := sectionT Y {w with x:=0}
  let V := (vOf Y Z).coeff
  let W := (wOf Y Z).coeff
  let L := (lOf Y Z).coeff
  (jetEvalA V W L x d,jetEvalB V W L x d,jetEvalC V W L x d (algebraMap ℚ R (1/8)))

omit [Nontrivial R] [Algebra ℚ R] in
theorem jet_line_scalar (p x d t a b w H r s f : R)
    (ha : 8*a=w+0*(8*(H-f)-r-s)) (hb : 8*b=w+d*(8*(H-f)-r-s)) :
    p*x*w+(2*t+p*d-2*t)*(8*H-r-s)=8*p*((x-1)*a+b+d*f) := by
  linear_combination -p*(x-1)*ha-p*hb

#print axioms jet_line_scalar

theorem jet_division_identity {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) (d : R) :
    let Z := sectionT Y {w with x:=0}
    let L := (lOf Y Z).coeff
    let M := jetOffset Y w
    let D := jetDivided Y w w.x d
    D.1=M.coeff 6+d*w.f ∧ D.2.1=M.coeff 5+d*w.g ∧
    8*D.2.2=mixed8 Y M+d*(8*(L 3-finiteHighTriple Y w 1)-Y.coeff 29*w.f-Y.coeff 30*w.g) := by
  let z := {w with x:=0}
  let Z := sectionT Y z
  let V := (vOf Y Z).coeff
  let W := (wOf Y Z).coeff
  let L := (lOf Y Z).coeff
  let M := jetOffset Y w
  have h : SectionOK Y z Z := sectionT_ok hy z
  obtain ⟨v6,v5,w2,w1,_⟩ := actual_second_H_constant hy z
  change V 6=Y.coeff 30-2*w.a at v6
  change V 5=Y.coeff 29-2*w.b at v5
  change W 2=3*w.a-Y.coeff 30 at w2
  change W 1=3*w.b-Y.coeff 29 at w1
  obtain ⟨h6,h5,h3⟩ := jet_offset_readout hy w
  change M.coeff 6=jetRaw6 V W L w.x at h6
  change M.coeff 5=jetRaw5 V W L w.x at h5
  change M.coeff 3=jetRaw3 V W L w.x at h3
  have lf : L 6=w.f := h.L6
  have lg : L 5=w.g := h.L5
  refine ⟨?_,?_,?_⟩
  · change jetRaw6 V W L w.x+d*L 6=M.coeff 6+d*w.f
    exact congrArg₂ (· + d*·) h6.symm lf
  · change jetRaw5 V W L w.x+d*L 5=M.coeff 5+d*w.g
    exact congrArg₂ (· + d*·) h5.symm lg
  change 8*jetEvalC V W L w.x d (algebraMap ℚ R (1/8))=mixed8 Y M+
    d*(8*(L 3-(L 3-W 2*w.g-W 1*w.f))-Y.coeff 29*w.f-Y.coeff 30*w.g)
  have h8 : 8*algebraMap ℚ R (1/8)=1 := by
    rw [←map_ofNat (algebraMap ℚ R) 8,←map_mul]
    norm_num
  unfold jetEvalC mixed8
  dsimp only
  rw [mul_sub,←mul_assoc (8:R) (algebraMap ℚ R (1/8)),h8,one_mul,lf,lg,
    ←h3,←h6,←h5,v6,v5,w2,w1]
  ring

/-- No division by x takes place here.  The same equation also
specializes to the first derivative over the dual numbers. -/
theorem jet_section_change {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    (hx : w.x*(w.x*hOf Y (sectionT Y {w with x:=0}))=0)
    (hs : w.x*w.s=0) (hr : w.x*w.r=0)
    (p x d : R) (hp : w.x=p*x) (hu : w.u=2*w.t+p*d) :
    let M := secS Y w-secS Y (jetReset w)
    let F := finiteHighTriple Y w
    let D := jetDivided Y w w.x 0
    let A := jetDivided Y w w.x d
    M.coeff 7=p*(x*F 1) ∧
    M.coeff 6=p*((x-1)*D.1+A.1) ∧ M.coeff 5=p*((x-1)*D.2.1+A.2.1) ∧
    mixed8 Y M=8*p*((x-1)*D.2.2+A.2.2+d*F 1)-4*w.x*F 2*w.u := by
  obtain ⟨a,b,c,e⟩ := jet_high_change hy w hx hs hr
  obtain ⟨a₀,b₀,c₀⟩ := jet_division_identity hy w 0
  obtain ⟨a₁,b₁,c₁⟩ := jet_division_identity hy w d
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [a,hp,mul_assoc]
  · rw [b,a₀,a₁,hp,hu]
    ring
  · rw [c,b₀,b₁,hp,hu]
    ring
  rw [e]
  conv_lhs => lhs; rw [hp,hu]
  exact congrArg (fun v => v-4*w.x*finiteHighTriple Y w 2*w.u)
    (jet_line_scalar p x d w.t _ _ _ _ _ _ _ c₀ c₁)

theorem jet_expr_graph (x : ℕ→R) (hx : (x 43)^2=0) (hy : (x 44)^2=0) :
    jetDivided (biActualY x) (biActualInput x) (x 4) (x 6)=
      (secondBiExprEval x jetExprA,secondBiExprEval x jetExprB,secondBiExprEval x jetExprC) := by
  obtain ⟨a,b,c⟩ := jet_expr_actual x hx hy
  exact Prod.ext a.symm (Prod.ext b.symm c.symm)

#print axioms jetDivided
#print axioms jet_division_identity
#print axioms jet_section_change
#print axioms jet_expr_graph
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
