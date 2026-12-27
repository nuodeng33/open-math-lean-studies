import SecondPoleLinkJetPairCore

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 59000
set_option maxRecDepth 3800

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetUpper (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)


set_option maxHeartbeats 135000 in
omit [Nontrivial E] in
theorem jet_upper_transfer (y : Fin 31→E) (u : Fin 10→E) (p x d : E)
    (Y P : D[X]) (M N : D × D × D) (J H X U : D)
    (zero : ∀ j : ℕ, 8≤j → P.coeff j=0)
    (hm : X=finiteBiScalar (p*x))
    (hu : U=2*finiteBiScalar (u 5)+finiteBiScalar p*finiteBiScalar d)
    (hs₁ : finiteScalePick 3 J=evalR 41 (biChartAssignment y u x d) biProjectedRow1)
    (hs₂ : finiteScalePick 3 H=evalR 41 (biChartAssignment y u x d) biProjectedRow2)
    (hM : let a := biChartAssignment y u (p*x) 0
          finiteScalePick 2 M.1=evalR 41 a chartPacked044Value680 ∧
          finiteScalePick 1 M.2.1=evalR 41 a chartPacked044Value681 ∧
          finiteScalePick 3 M.2.2=evalR 41 a chartPacked044Value682)
    (hN : let a := biChartAssignment y u (p*x) d
          finiteScalePick 2 N.1=evalR 41 a chartPacked044Value680 ∧
          finiteScalePick 1 N.2.1=evalR 41 a chartPacked044Value681 ∧
          finiteScalePick 3 N.2.2=evalR 41 a chartPacked044Value682)
    (hc : let m : E →+* D := finiteBiScalar
          P.coeff 7=m p*(m x*J) ∧
          P.coeff 6=m p*((m x-1)*M.1+N.1) ∧ P.coeff 5=m p*((m x-1)*M.2.1+N.2.1) ∧
          mixed8 Y P=8*m p*((m x-1)*M.2.2+N.2.2+m d*J)-4*X*H*U)
    (i : Fin 7) : jetRead Y P i=jetUpper y u p x d i := by
  let s := biChartAssignment y u x d
  let m : E →+* D := finiteBiScalar
  have h7 := hc.1
  have h6 := hc.2.1
  have h5 := hc.2.2.1
  have h3 := hc.2.2.2
  fin_cases i
  · change finiteScalePick 3 (P.coeff 11)=0
    rw [zero 11 (by decide)]
    rfl
  · change finiteScalePick 2 (P.coeff 10)=0
    rw [zero 10 (by decide)]
    rfl
  · change finiteScalePick 1 (P.coeff 9)=0
    rw [zero 9 (by decide)]
    rfl
  · change finiteScalePick 3 (corr Y P 7 10 9 (1/4))=p*(x*evalR 41 s biProjectedRow1)
    change P.coeff 7=finiteBiScalar p*(finiteBiScalar x*J) at h7
    rw [corr,zero 10 (by decide),zero 9 (by decide),mul_zero,mul_zero,add_zero,mul_zero,
      sub_zero,h7,finiteBiPick3_scalar_mul,finiteBiPick3_scalar_mul,hs₁]
  · change finiteScalePick 2 (P.coeff 6)=p*((x-1)*evalR 41 (biChartAssignment y u (p*x) 0)
       chartPacked044Value680+evalR 41 (biChartAssignment y u (p*x) d) chartPacked044Value680)
    change P.coeff 6=finiteBiScalar p*((finiteBiScalar x-1)*M.1+N.1) at h6
    rw [h6,jet_pick_pure 2 (by decide),hM.1,hN.1]
  · change finiteScalePick 1 (P.coeff 5)=p*((x-1)*evalR 41 (biChartAssignment y u (p*x) 0)
       chartPacked044Value681+evalR 41 (biChartAssignment y u (p*x) d) chartPacked044Value681)
    change P.coeff 5=finiteBiScalar p*((finiteBiScalar x-1)*M.2.1+N.2.1) at h5
    rw [h5,jet_pick_pure 1 (by decide),hM.2.1,hN.2.1]
  change mixed8 Y P=8*m p*((m x-1)*M.2.2+N.2.2+m d*J)-4*X*H*U at h3
  rw [hm,hu] at h3
  change finiteScalePick 3 (corr Y P 3 6 5 (1/8))=p*((x-1)*evalR 41
    (biChartAssignment y u (p*x) 0) chartPacked044Value682+evalR 41
    (biChartAssignment y u (p*x) d) chartPacked044Value682+d*evalR 41 s biProjectedRow1)-
      algebraMap ℚ E (1/2)*(p*x)*evalR 41 s biProjectedRow2*(2*u 5+p*d)
  rw [jet_pick_mixed Y P p x d (u 5) M.2.2 N.2.2 J H h3,hs₁,hs₂,hM.2.2,hN.2.2]

#print axioms jet_upper_transfer

omit [Nontrivial E] [Algebra ℚ E] in
theorem jet_base_scalar (r : E) : finiteJetMonomial 0 r=finiteBiScalar r := rfl

omit [Nontrivial E] in
theorem jet_third_high (Y : D[X]) (w : RowInput D) (h : w.x=0) :
    finiteHighTriple Y w 2=3*hOf Y (sectionT Y w) := by
  change 3*hOf Y (sectionT Y {w with x:=0})=_
  rw [show {w with x:=0}=w by rw [←h]]

def jetPackedAt (y : Fin 31→E) (u : Fin 10→E) (t r : E) (Q : D × D × D) : Prop :=
  let a := biChartAssignment y u t r
  finiteScalePick 2 Q.1=evalR 41 a chartPacked044Value680 ∧
    finiteScalePick 1 Q.2.1=evalR 41 a chartPacked044Value681 ∧
    finiteScalePick 3 Q.2.2=evalR 41 a chartPacked044Value682

set_option maxHeartbeats 90000 in
theorem jet_limits_step (y : Fin 31→E) (u : Fin 10→E) (p x d r : E) :
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let w := jetPoint (finiteLowRowJet u) p x d
    jetPackedAt y u (p*x) r (jetDivided Y w w.x (finiteBiScalar r)) := by
  let w := jetPoint (finiteLowRowJet u) p x d
  have hx : w.x=finiteBiScalar (p*x) := (map_mul finiteBiScalar p x).symm
  have h := jet_divided_assignment y u (p*x) r
  dsimp only at h
  rw [jet_base_scalar,jet_base_scalar] at h
  dsimp only
  unfold w at hx
  rw [hx,jet_divided_eq]
  exact h

set_option maxHeartbeats 90000 in
theorem jet_high_step (y : Fin 31→E) (u : Fin 10→E) (p x d : E) :
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let w := jetPoint (finiteLowRowJet u) p x d
    let s := biChartAssignment y u x d
    finiteScalePick 3 (finiteHighTriple Y w 1)=evalR 41 s biProjectedRow1 ∧
      finiteScalePick 3 (finiteHighTriple Y w 2)=evalR 41 s biProjectedRow2 := by
  dsimp only
  rw [jet_triple_eq]
  have h₁ := jet_tag_J (biChartAssignment y u x d)
  have h₂ := jet_tag_H (biChartAssignment y u x d)
  unfold modelY at h₁
  dsimp only [modelY] at h₂
  rw [biChartAssignment_labels,biChartAssignment_fields] at h₁ h₂
  refine ⟨h₁,?_⟩
  rw [jet_third_high _ (finiteLowRowJet u) rfl,h₂]
  rfl

theorem jet_sec_vanish {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
    {Y : R[X]} (hy : Centered Y 32) (w z : RowInput R) (j : ℕ) (hj : 8≤j) :
    (secS Y w-secS Y z).coeff j=0 :=
  coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_sub_le _ _) (lt_of_lt_of_le
      (max_lt (secS_bound hy w) (secS_bound hy z)) hj))

#print axioms jet_sec_vanish

def jetEnter {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
    (Y : R[X]) (w : RowInput R) : Prop :=
  w.x*(w.x*hOf Y (sectionT Y {w with x:=0}))=0 ∧ w.x*w.s=0 ∧ w.x*w.r=0

#print axioms jetEnter

/-- Freeze the opaque section data before specializing to a double dual
number. This avoids normalizing a whole symbolic division to compare
two proofs of the coefficient identities. -/
theorem jet_section_lift {R T : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R] [CommRing T]
    (m : T →+* R) (p x d t : T) (Y : R[X]) (w : RowInput R)
    (hy : Centered Y 32) (ht : w.t=m t) (hx : w.x=m p*m x)
    (hu : w.u=2*w.t+m p*m d)
    (hi : jetEnter Y w)
    (pack : T → R × R × R → Prop) (top : R → R → Prop) (readout : R[X] → Prop)
    (htop : top (finiteHighTriple Y w 1) (finiteHighTriple Y w 2))
    (lim : ∀ r, pack r (jetDivided Y w w.x (m r)))
    (step : ∀ (P : R[X]) (M N : R × R × R) (J H : R),
      (∀ j : ℕ, 8≤j → P.coeff j=0) →
      w.x=m (p*x) → w.u=2*m t+m p*m d → top J H → pack 0 M → pack d N →
      (P.coeff 7=m p*(m x*J) ∧
       P.coeff 6=m p*((m x-1)*M.1+N.1) ∧ P.coeff 5=m p*((m x-1)*M.2.1+N.2.1) ∧
       mixed8 Y P=8*m p*((m x-1)*M.2.2+N.2.2+m d*J)-4*w.x*H*w.u) →
      readout P) : readout (secS Y w-secS Y (jetReset w)) := by
  unfold jetEnter at hi
  have j := jet_section_change hy w hi.1 hi.2.1 hi.2.2 (m p) (m x) (m d) hx hu
  have first := lim 0
  rw [map_zero] at first
  rw [ht] at hu
  exact step _ _ _ _ _ (jet_sec_vanish hy w (jetReset w)) (hx.trans (map_mul m p x).symm)
    hu htop first (lim d) j

#print axioms jet_section_lift

set_option maxHeartbeats 450000 in
theorem jet_upper_at (y : Fin 31→E) (u : Fin 10→E) (p x d : E)
    (Y : D[X]) (w : RowInput D) (hy : Centered (R:=D) Y 32)
    (ht : w.t=finiteBiScalar (u 5))
    (hx : w.x=finiteBiScalar p*finiteBiScalar x)
    (hu : w.u=2*w.t+finiteBiScalar p*finiteBiScalar d)
    (hi : jetEnter (R:=D) Y w)
    (htop : finiteScalePick 3 (finiteHighTriple Y w 1)=
        evalR 41 (biChartAssignment y u x d) biProjectedRow1 ∧
      finiteScalePick 3 (finiteHighTriple Y w 2)=evalR 41 (biChartAssignment y u x d) biProjectedRow2)
    (lim : ∀ r : E, jetPackedAt y u (p*x) r (jetDivided Y w w.x (finiteBiScalar r)))
    (i : Fin 7) :
    jetRead Y (secS Y w-secS Y (jetReset w)) i=jetUpper y u p x d i := by
  let s := biChartAssignment y u x d
  have lift := @jet_section_lift D E (inferInstanceAs (CommRing D))
    (inferInstanceAs (Nontrivial D)) (inferInstanceAs (Algebra ℚ D)) (inferInstanceAs (CommRing E))
    (finiteBiScalar (E:=E)) p x d (u 5) Y w hy ht hx hu
  refine lift hi
    (jetPackedAt y u (p*x))
    (fun J H => finiteScalePick 3 J=evalR 41 s biProjectedRow1 ∧
      finiteScalePick 3 H=evalR 41 s biProjectedRow2)
    (fun P => jetRead Y P i=jetUpper y u p x d i) htop lim ?_
  intro P M N J H zero ex eu k b c e
  exact jet_upper_transfer y u p x d Y P M N J H w.x w.u zero ex eu k.1 k.2 b c e i

#print axioms jet_base_scalar
#print axioms jet_third_high
#print axioms jetPackedAt
#print axioms jet_limits_step
#print axioms jet_high_step
#print axioms jet_upper_at

set_option maxHeartbeats 135000 in
theorem jet_upper_eq (y : Fin 31→E) (u : Fin 10→E) (p x d : E)
    (hs : p^2*u 7=0) (hr : p^2*u 8=0)
    (hh : p^2*evalR 41 (biChartAssignment y u x d) biProjectedRow2=0) (i : Fin 7) :
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let w := jetPoint (finiteLowRowJet u) p x d
    jetRead Y (secS Y w-secS Y (jetReset w)) i=jetUpper y u p x d i := by
  exact jet_upper_at y u p x d (NormalB.target (fun j => finiteJetMonomial j.val (y j)))
    (jetPoint (finiteLowRowJet u) p x d) (NormalB.target_top _) rfl rfl rfl
    (jet_upper_inputs y u p x d hs hr hh) (jet_high_step y u p x d) (jet_limits_step y u p x d) i

#print axioms jet_upper_eq
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

