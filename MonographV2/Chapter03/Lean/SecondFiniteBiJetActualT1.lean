import SecondFiniteBiDirectDiv000
import SecondFiniteBiDirectDiv001
import SecondFiniteBiDirectDiv002
import SecondFiniteBiDirectDiv003
import SixthJetSlotOps
import BRowSection

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
variable {A:Type} [CommRing A] [Algebra ℚ A]
def biActualValue2:RP:=[(29642774844752946028434172162224104410437116074403984394101141506025761187827712,(1:ℚ)/1)]
def biActualValue3:RP:=[(463168356949264781694283940034751631413079938662562256157830336031652518821888,(1:ℚ)/1)]
def biActualValue5:RP:=[(1073741824,(1:ℚ)/1)]
def biActualValue7:RP:=[(4398046511104,(1:ℚ)/1)]
def biActualValue8:RP:=[(29642774844752946028434172162224104410437116074403984394101141506307236164534272,(1:ℚ)/1)]
def biActualValue9:RP:=[(463168356949264781694283940034751631413079938662562256157830354046051028041728,(1:ℚ)/1)]
def biActualValue14:RP:=[(30105943201702210810128456102258856041850197342294542435174844745864473986727936,(1:ℚ)/3)]
def biActualValue204:RP:=[(30105943201702210810128456102258856041850196013066546650258971842057413706383425,(-6:ℚ)/1),(30105943201702210810128456102258856041850196013066546650258972994978918313230400,(3:ℚ)/4),(30105943201702210810128456102258856041850196013066546650259045629033708544589825,(3:ℚ)/4),(30105943201702210810128456102258856041850196013066546650259046781955213151436800,(9:ℚ)/32),(30105943201702210810128456102258856041850196013066546650263694208540283351597056,(1:ℚ)/1)]
def biActualValue205:RP:=[(30105943201702210810128456102258856041850196013066546650258971842057413706383425,(-2:ℚ)/1),(30105943201702210810128456102258856041850196013066546650258972994978918313230400,(1:ℚ)/4),(30105943201702210810128456102258856041850196013066546650259045629033708544589825,(1:ℚ)/4),(30105943201702210810128456102258856041850196013066546650259046781955213151436800,(3:ℚ)/32),(30105943201702210810128456102258856041850196013066546650263694208540283351597056,(1:ℚ)/3)]

/-- Actual finite-source labels before the two marked coefficient extractions. -/
def biActualY (x:ℕ→A):A[X]:=slotPoly (biEvalSlotTable x biDirectDiv000P)
def biActualInput (x:ℕ→A):RowInput A:={
  a:=evalR 45 x biDirectDiv000Value18,b:=evalR 45 x biDirectDiv000Value21,
  d:=evalR 45 x biDirectDiv000Value12,f:=evalR 45 x biActualValue2,g:=evalR 45 x biActualValue3,
  x:=0,t:=evalR 45 x biActualValue5,u:=0,c:=evalR 45 x biActualValue7,
  s:=evalR 45 x biActualValue8,r:=evalR 45 x biActualValue9}
def biActualE (x:ℕ→A):A:=evalR 45 x biActualValue14
lemma biActual_zero (x:ℕ→A):evalR 45 x biDirectDiv000Value50=0:=rfl
lemma biActual_one (x:ℕ→A):evalR 45 x biDirectDiv000Value51=1:=by
  have he:biDirectDiv000Value51=[(0,1)]:=by decide +kernel
  rw [he]
  simp [evalR,evalMKey_zero]

/-- Exact original T0, every coefficient including those outside its cap. -/
theorem biActual_T0 (x:ℕ→A):T0 (biActualInput x)=slotPoly (biEvalSlotTable x biDirectDiv000Q):=by
  ext i
  rw [slotPoly_coeff,T0]
  by_cases hi:i<13
  · interval_cases i <;> simp [biActualInput,biEvalSlotTable,biDirectDiv000Q,coeff_C_mul,coeff_X_pow,biActual_zero,biActual_one]
  · have hlen:(biEvalSlotTable x biDirectDiv000Q).length ≤ i := by
      simpa [biEvalSlotTable,biDirectDiv000Q] using (show 13 ≤ i from by omega)
    rw [List.getD_eq_default _ _ hlen]
    simp [coeff_C_mul,coeff_X_pow,show i ≠ 12 from by omega,show i ≠ 10 from by omega,show i ≠ 9 from by omega,show i ≠ 8 from by omega]

variable [Nontrivial A]

/-- Exact first original monic chain computes the actual lOf at T0.
Each division is consumed from its independent direct convolution proof. -/
theorem biActual_T0_L (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    lOf (biActualY x) (T0 (biActualInput x))=slotPoly (biEvalSlotTable x biDirectDiv002R):=by
  have d0 := congrArg Prod.fst (biDirectDiv000_sound x hx hy)
  have d1 := congrArg Prod.fst (biDirectDiv001_sound x hx hy)
  have d2 := congrArg Prod.snd (biDirectDiv002_sound x hx hy)
  have h0:biActualY x /ₘ T0 (biActualInput x)=slotPoly (biEvalSlotTable x biDirectDiv001P):=by
    rw [biActual_T0]; exact d0
  have h1:(biActualY x /ₘ T0 (biActualInput x)) /ₘ T0 (biActualInput x)=slotPoly (biEvalSlotTable x biDirectDiv002Q):=by
    rw [h0,biActual_T0];exact d1
  unfold lOf vOf
  rw [h1,biActual_T0]
  exact d2

/-- The first literal low-row correction is precisely the genuine fixL at
index seven, not a separately posited normalized polynomial. -/
theorem biActual_T1 (x:ℕ→A) (hx:(x 43)^2=0) (hy:(x 44)^2=0):
    T1 (biActualY x) (biActualInput x)=slotPoly (biEvalSlotTable x biDirectDiv003Q):=by
  have hs:evalR 45 x biDirectDiv000Value50-evalR 45 x biDirectDiv002Value189=evalR 45 x biActualValue204:=
    checked_sub 45 x _ _ _ (by decide +kernel)
  have ht:algebraMap ℚ A (1/3)*evalR 45 x biActualValue204=evalR 45 x biActualValue205:=
    checked_scale 45 x _ _ (1/3) (by decide +kernel)
  have hc:third (0-(lOf (biActualY x) (T0 (biActualInput x))).coeff 7)=evalR 45 x biActualValue205:=by
    rw [biActual_T0_L x hx hy,slotPoly_coeff]
    change third (0-evalR 45 x biDirectDiv002Value189)=_
    rw [third,←biActual_zero x,hs,ht]
  unfold T1 fixL
  rw [hc,biActual_T0]
  symm
  apply slotPoly_add_at _ _ _ 7 13 (by simp [biEvalSlotTable,biDirectDiv000Q]) (by simp [biEvalSlotTable,biDirectDiv003Q]) (by decide)
  intro i hi
  have h205:biDirectDiv003Value205=biActualValue205:=by decide +kernel
  interval_cases i <;> simp [biEvalSlotTable,biDirectDiv003Q,biDirectDiv000Q,biActual_zero,h205]
  all_goals rfl

#print axioms biActual_T0
#print axioms biActual_T0_L
#print axioms biActual_T1
end
end MultiplicationBudget.BRowBridge
