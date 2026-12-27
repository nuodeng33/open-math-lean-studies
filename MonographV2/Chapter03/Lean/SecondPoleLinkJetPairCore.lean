import SecondPoleLinkJetHeads
import SecondPoleLinkJetTower
import SecondPoleLinkJetDivide

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 59000
set_option maxRecDepth 3800

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetTag (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)

/-- Give the e slot the precise mixed scalar, without discarding
the other components unless they have actually vanished. -/
theorem jet_tag_H (s : ℕ→E) :
    let w := finiteLowRowJet (biScalarFields s)
    let Y := modelY s
    3*hOf Y (sectionT Y w)=finiteJetMonomial 3 (evalR 41 s biProjectedRow2) := by
  let z := finiteBiLabels s
  let a := evalR 45 z biHighValue690
  have hx : (z 43)^2=0 := finiteBiLabels_first s
  have hy : (z 44)^2=0 := finiteBiLabels_second s
  have h := biActual_H z hx hy
  change 3*hOf (biActualY (finiteBiLabels s))
    (sectionT (biActualY (finiteBiLabels s)) (biActualInput (finiteBiLabels s)))=a at h
  rw [biNormalizedTarget,biNormalizedInput] at h
  have h0 : finiteScalePick 0 a=0 := by
    unfold a z
    rw [finiteBi_evalR_selected,show finiteBiRetain 45 0 biHighValue690=[] by decide +kernel]
    rfl
  have h1 : finiteScalePick 1 a=0 := by
    unfold a z
    rw [finiteBi_evalR_selected,show finiteBiRetain 45 1 biHighValue690=[] by decide +kernel]
    rfl
  have h2 : finiteScalePick 2 a=0 := by
    unfold a z
    rw [finiteBi_evalR_selected,show finiteBiRetain 45 2 biHighValue690=[] by decide +kernel]
    rfl
  refine h.trans ?_
  apply TrivSqZeroExt.ext
  · exact TrivSqZeroExt.ext h0 h2
  exact TrivSqZeroExt.ext h1 (biProjectedRow2_selected s)

#print axioms jet_tag_H

theorem jet_tag_J (s : ℕ→E) :
    finiteScalePick 3 (finiteHighTriple (modelY s) (finiteLowRowJet (biScalarFields s)) 1)=
      evalR 41 s biProjectedRow1 := by
  let z := finiteBiLabels s
  have h := biActual_h1 z (finiteBiLabels_first s) (finiteBiLabels_second s)
  unfold z at h
  rw [biNormalizedTarget,biNormalizedInput] at h
  exact (congrArg (finiteScalePick 3) h).trans (biProjectedRow1_selected s)

#print axioms jet_tag_J

def jetInputs (u : Fin 10→E) (p e c : E) : Fin 10→E :=
  ![u 0,u 1,u 2,u 3,u 4,u 5,c,p*u 7,p*u 8,e]

def jetPoint (w : RowInput D) (p x d : E) :=
  pairedLine w (finiteBiScalar p) (finiteBiScalar x) (finiteBiScalar d)

omit [Nontrivial E] [Algebra ℚ E] in
theorem jet_step_mono (j : ℕ) (p x : E) :
    finiteJetMonomial j (p*x)=finiteBiScalar p*finiteJetMonomial j x := by
  rw [finiteJetMonomial_bi,finiteJetMonomial_bi,map_mul]
  ring

#print axioms jet_step_mono

omit [Nontrivial E] in
theorem jet_seed_eq (Y : D[X]) (w z : RowInput D)
    (a : w.a=z.a) (b : w.b=z.b) (d : w.d=z.d) (f : w.f=z.f) (g : w.g=z.g) :
    sectionT Y {w with x:=0}=sectionT Y {z with x:=0} := by
  simp only [sectionT,T5,T4,T3,T2,T1,T0,a,b,d,f,g]

omit [Nontrivial E] in
theorem jet_low_eq (Y : D[X]) (w z : RowInput D) (e : D)
    (a : w.a=z.a) (b : w.b=z.b) (d : w.d=z.d) (f : w.f=z.f) (g : w.g=z.g)
    (t : w.t=z.t) (c : w.c=z.c) (s : w.s=z.s) (r : w.r=z.r) :
    finiteLowProgram Y w e=finiteLowProgram Y z e := by
  have ht := jet_seed_eq Y w z a b d f g
  simp only [finiteLowProgram,finiteLowD,finiteLowT,ht]
  simp only [t,c,s,r]

omit [Nontrivial E] in
theorem jet_triple_eq (Y : D[X]) (w : RowInput D) (p x u : E) :
    finiteHighTriple Y (jetPoint w p x u)=finiteHighTriple Y w := by
  have ht := jet_seed_eq Y (jetPoint w p x u) w rfl rfl rfl rfl rfl
  simp only [finiteHighTriple,ht]
  rfl

omit [Nontrivial E] in
theorem jet_divided_eq (Y : D[X]) (w : RowInput D) (p x u : E) (a b : D) :
    jetDivided Y (jetPoint w p x u) a b=jetDivided Y w a b := by
  have ht := jet_seed_eq Y (jetPoint w p x u) w rfl rfl rfl rfl rfl
  simp only [jetDivided,ht]

#print axioms jet_seed_eq
#print axioms jet_low_eq
#print axioms jet_triple_eq
#print axioms jet_divided_eq

omit [Nontrivial E] in
theorem jet_model_low (y : Fin 31→E) (u : Fin 10→E) (p x d e c : E) :
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let w := jetPoint (finiteLowRowJet u) p x d
    let s := biChartAssignment y (jetInputs u p e c) x d
    modelLow s=finiteLowProgram Y {w with c:=finiteBiScalar c} (finiteJetMonomial 3 e) := by
  dsimp only
  rw [modelLow,modelY,biChartAssignment_labels,biChartAssignment_fields]
  have hs : (finiteLowRowJet (jetInputs u p e c)).s=finiteBiScalar p*(finiteLowRowJet u).s :=
    jet_step_mono 2 p (u 7)
  have hr : (finiteLowRowJet (jetInputs u p e c)).r=finiteBiScalar p*(finiteLowRowJet u).r :=
    jet_step_mono 1 p (u 8)
  exact jet_low_eq _ _ _ _ rfl rfl rfl rfl rfl rfl rfl hs hr

#print axioms jet_model_low

theorem jet_point_eta (y : Fin 31→E) (u : Fin 10→E) (p x d : E) :
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let w := jetPoint (finiteLowRowJet u) p x d
    let H := evalR 41 (biChartAssignment y u x d) biProjectedRow2
    w.x*hOf Y (sectionT Y {w with x:=0})=finiteJetMonomial 3 (p*x*(algebraMap ℚ E (1/3)*H)) := by
  let s := biChartAssignment y u x d
  let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
  let v := finiteLowRowJet u
  let h := hOf Y (sectionT Y v)
  let j := jetPoint v p x d
  have hs : sectionT Y {j with x:=0}=sectionT Y v :=
    jet_seed_eq Y j v rfl rfl rfl rfl rfl
  have he := jet_tag_H s
  unfold modelY s at he
  rw [biChartAssignment_labels,biChartAssignment_fields] at he
  change 3*h=finiteJetMonomial 3 (evalR 41 s biProjectedRow2) at he
  have h3 : finiteBiScalar (algebraMap ℚ E (1/3))*3=1 := by
    have hh : algebraMap ℚ E (1/3)*3=1 := by
      rw [←map_ofNat (algebraMap ℚ E) 3,←map_mul]
      norm_num
    rw [←map_ofNat (finiteBiScalar (E:=E)) 3,←map_mul,hh,map_one]
  change j.x*hOf Y (sectionT Y {j with x:=0})=_
  rw [hs]
  change finiteBiScalar p*finiteBiScalar x*h=finiteJetMonomial 3
    (p*x*(algebraMap ℚ E (1/3)*evalR 41 s biProjectedRow2))
  rw [jet_step_mono,jet_step_mono,←he,←mul_assoc (finiteBiScalar (algebraMap ℚ E (1/3))),h3,one_mul,map_mul]

#print axioms jetInputs
#print axioms jetPoint
#print axioms jet_point_eta
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 59000
set_option maxRecDepth 3800

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetResponse (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)


def jetUpper (y : Fin 31→E) (u : Fin 10→E) (p x d : E) : Fin 7→E :=
  let s := biChartAssignment y u x d
  let H := evalR 41 s biProjectedRow2
  let J := evalR 41 s biProjectedRow1
  let cut := fun r => (x-1)*evalR 41 (biChartAssignment y u (p*x) 0) r+
    evalR 41 (biChartAssignment y u (p*x) d) r
  ![0,0,0,p*(x*J),p*cut chartPacked044Value680,p*cut chartPacked044Value681,
    p*(cut chartPacked044Value682+d*J)-algebraMap ℚ E (1/2)*(p*x)*H*(2*u 5+p*d)]

omit [Nontrivial E] [Algebra ℚ E] in
theorem jet_pick_pure (c : ℕ) (hc : c=1 ∨ c=2) (p x : E) (A B : D) :
    finiteScalePick c (finiteBiScalar p*((finiteBiScalar x-1)*A+B))=
    p*((x-1)*finiteScalePick c A+finiteScalePick c B) := by
  rw [show finiteBiScalar x-1=finiteBiScalar (x-1) by rw [map_sub,map_one]]
  have f2 (a : E) (v : D) : finiteScalePick 2 (finiteBiScalar a*v)=a*finiteScalePick 2 v := by
    change a*v.fst.snd+0*v.fst.fst=a*v.fst.snd
    rw [zero_mul,add_zero]
  have f1 (a : E) (v : D) : finiteScalePick 1 (finiteBiScalar a*v)=a*finiteScalePick 1 v := by
    change a*v.snd.fst+0*v.fst.fst=a*v.snd.fst
    rw [zero_mul,add_zero]
  rcases hc with rfl|rfl
  · rw [f1,show ∀ a b : D, finiteScalePick 1 (a+b)=finiteScalePick 1 a+finiteScalePick 1 b from
       fun a b => rfl,f1]
  rw [f2,show ∀ a b : D, finiteScalePick 2 (a+b)=finiteScalePick 2 a+finiteScalePick 2 b from
    fun a b => rfl,f2]

#print axioms jet_pick_pure

omit [Nontrivial E] in
theorem jet_pick_mixed (Y P : D[X]) (p x d t : E) (A B J H : D)
    (he : mixed8 Y P=8*finiteBiScalar p*((finiteBiScalar x-1)*A+B+finiteBiScalar d*J)-
      4*finiteBiScalar (p*x)*H*(2*finiteBiScalar t+finiteBiScalar p*finiteBiScalar d)) :
    finiteScalePick 3 (corr Y P 3 6 5 (1/8))=
      p*((x-1)*finiteScalePick 3 A+finiteScalePick 3 B+d*finiteScalePick 3 J)-
        algebraMap ℚ E (1/2)*(p*x)*finiteScalePick 3 H*(2*t+p*d) := by
  let m : E →+* D := finiteBiScalar
  have h8 : algebraMap ℚ D (1/8)*8=1 := by
    rw [←map_ofNat (algebraMap ℚ D) 8,←map_mul]
    norm_num
  have h4 : algebraMap ℚ D (1/8)*4=m (algebraMap ℚ E (1/2)) := by
    rw [←map_ofNat (algebraMap ℚ D) 4,←map_mul,show (1:ℚ)/8*4=1/2 by norm_num]
    exact congrArg (fun f : ℚ→+*D => f (1/2)) (RingHom.ext_rat _ (m.comp (algebraMap ℚ E)))
  have ht : m (2*t+p*d)=2*finiteBiScalar t+finiteBiScalar p*finiteBiScalar d := by
    rw [map_add,map_mul,map_ofNat,map_mul]
  have h : corr Y P 3 6 5 (1/8)=m p*(m (x-1)*A+B+m d*J)-
      m (algebraMap ℚ E (1/2)*(p*x)*(2*t+p*d))*H := by
    have hr : corr Y P 3 6 5 (1/8)=algebraMap ℚ D (1/8)*mixed8 Y P := by
      unfold corr mixed8
      linear_combination -P.coeff 3*h8
    rw [hr,he,map_sub,map_one,map_mul m _ (2*t+p*d),ht,map_mul m _ (p*x),←h4]
    change algebraMap ℚ D _*(8*m p*((m x-1)*A+B+m d*J)-4*m (p*x)*H*(2*m t+m p*m d))=_
    linear_combination m p*((m x-1)*A+B+m d*J)*h8
  rw [h]
  unfold m
  simp only [finiteBiPick3_sub,finiteBiPick3_scalar_mul,finiteBiPick3_add]
  ring

#print axioms jet_pick_mixed

theorem jet_upper_inputs (y : Fin 31→E) (u : Fin 10→E) (p x d : E)
    (hs : p^2*u 7=0) (hr : p^2*u 8=0)
    (hh : p^2*evalR 41 (biChartAssignment y u x d) biProjectedRow2=0) :
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let w := jetPoint (finiteLowRowJet u) p x d
    w.x*(w.x*hOf Y (sectionT Y {w with x:=0}))=0 ∧ w.x*w.s=0 ∧ w.x*w.r=0 := by
  let H := evalR 41 (biChartAssignment y u x d) biProjectedRow2
  let m : E →+* D := finiteBiScalar
  have step (j : ℕ) (a b : E) (h : p^2*b=0) :
      m p*m x*(m p*finiteJetMonomial j (a*b))=0 := by
    rw [show m p*m x*(m p*finiteJetMonomial j (a*b))=
      m (p^2*x)*finiteJetMonomial j (a*b) by rw [map_mul,map_pow];ring,
      show m=finiteBiScalar from rfl,←jet_step_mono,
      show p^2*x*(a*b)=x*a*(p^2*b) by ring,h,mul_zero]
    rw [finiteJetMonomial_bi,map_zero,zero_mul,zero_mul]
  refine ⟨?_,?_,?_⟩
  · rw [jet_point_eta y u p x d]
    change m p*m x*finiteJetMonomial 3 (p*x*(algebraMap ℚ E (1/3)*H))=0
    rw [mul_assoc p,←mul_assoc x,jet_step_mono]
    exact step 3 _ _ hh
  · change m p*m x*(m p*finiteJetMonomial 2 (u 7))=0
    simpa only [one_mul] using step 2 1 _ hs
  change m p*m x*(m p*finiteJetMonomial 1 (u 8))=0
  simpa only [one_mul] using step 1 1 _ hr

#print axioms jetUpper
#print axioms jet_upper_inputs
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

