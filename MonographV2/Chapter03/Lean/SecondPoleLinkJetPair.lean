import SecondPoleLinkJetPairUpper

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 59000
set_option maxRecDepth 3800

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetPair (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)


def jetMark (y : Fin 31→E) (u : Fin 10→E) (p x d : E) :=
  p*x*(algebraMap ℚ E (1/3)*evalR 41 (biChartAssignment y u x d) biProjectedRow2)

def jetCut (y : Fin 31→E) (u : Fin 10→E) (p x d c : E) (i : Fin 7) :=
  evalR 41 (biChartAssignment y (jetInputs u p (jetMark y u p x d) c) x d) (jetLowRP i)

def jetLower (y : Fin 31→E) (u : Fin 10→E) (p x d δ : E) (i : Fin 7) :=
  δ*jetCut y u p x d 0 i+(jetCut y u p x d 1 i-jetCut y u p x d 0 i)

theorem jet_lower_eq (y : Fin 31→E) (u : Fin 10→E) (p x d δ : E) (i : Fin 7) :
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let w := jetPoint (finiteLowRowJet u) p x d
    let e := w.x*hOf Y (sectionT Y {w with x:=0})
    jetRead Y (finiteConstantProgram Y w e (finiteBiScalar δ)) i=jetLower y u p x d δ i := by
  let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
  let w := jetPoint (finiteLowRowJet u) p x d
  let e := w.x*hOf Y (sectionT Y {w with x:=0})
  have he : e=finiteJetMonomial 3 (jetMark y u p x d) := jet_point_eta y u p x d
  have h (c : E) : jetRead Y (finiteLowProgram Y {w with c:=finiteBiScalar c} e) i=
      jetCut y u p x d c i := by
    let a := jetMark y u p x d
    have h₀ := jet_read_program (biChartAssignment y (jetInputs u p a c) x d) i
    rw [jet_model_low y u p x d a c,modelY,biChartAssignment_labels] at h₀
    rw [he]
    exact h₀
  have h₀ := h 0
  have h₁ := h 1
  rw [map_zero] at h₀
  rw [map_one] at h₁
  change jetRead Y (finiteConstantProgram Y w e (finiteBiScalar δ)) i=_
  rw [finiteConstantProgram,finiteLowSlope,jet_read_add,jet_read_scale,jet_read_sub,h₀,h₁]
  rfl

#print axioms jet_lower_eq

theorem jet_lower_reset (y : Fin 31→E) (u : Fin 10→E) (p x d : E) (i : Fin 7) :
    let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
    let w := jetReset (jetPoint (finiteLowRowJet u) p x d)
    let e := w.x*hOf Y (sectionT Y {w with x:=0})
    jetRead Y (finiteConstantProgram Y w e 0) i=jetLower y u 0 x d 0 i := by
  have h := jet_lower_eq y u 0 x d 0 i
  dsimp only at h
  rw [map_zero] at h
  have he : jetPoint (finiteLowRowJet u) 0 x d=
      jetReset (jetPoint (finiteLowRowJet u) p x d) := by
    unfold jetPoint pairedLine jetReset
    simp only [map_zero,zero_mul,add_zero]
  rw [he] at h
  exact h

#print axioms jet_lower_reset

theorem jet_pair_read (y : Fin 31→E) (u : Fin 10→E) (p x d δ : E)
    (hs : p^2*u 7=0) (hr : p^2*u 8=0)
    (hh : p^2*evalR 41 (biChartAssignment y u x d) biProjectedRow2=0)
    (hz : ∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
      ((finiteConstantPaired (NormalB.target (fun j => finiteJetMonomial j.val (y j)))
        (jetPoint (finiteLowRowJet u) p x d) (finiteBiScalar δ)).coeff (finiteLowDegree i))=0)
    (i : Fin 7) :
    jetLower y u p x d δ i-jetLower y u 0 x d 0 i+jetUpper y u p x d i=0 := by
  let Y := NormalB.target (fun j => finiteJetMonomial j.val (y j))
  let w := jetPoint (finiteLowRowJet u) p x d
  let z := jetReset w
  have hy : Centered Y 32 := NormalB.target_top _
  have h₀ (j : Fin 7) : finiteScalePick (finiteLowDegree j)
      ((finiteConstantPaired Y z 0).coeff (finiteLowDegree j))=0 := by
    have hj : 4<finiteLowDegree j ∨ finiteLowDegree j=3 := by fin_cases j <;> decide
    rw [finiteConstantPaired_base hy z rfl rfl rfl rfl _ hj]
    fin_cases j <;> rfl
  have a := jet_read_zero y _ hz i
  have b := jet_read_zero y _ h₀ i
  have c := jet_lower_eq y u p x d δ i
  have e := jet_lower_reset y u p x d i
  have f := jet_upper_eq y u p x d hs hr hh i
  dsimp only at c e f
  rw [←c,←e,←f,jet_read_sub]
  change jetRead Y (finiteConstantPaired Y w (finiteBiScalar δ)) i=0 at a
  change jetRead Y (finiteConstantPaired Y z 0) i=0 at b
  unfold finiteConstantPaired at a b
  dsimp only at a b
  rw [jet_read_add] at a b
  change jetRead Y (finiteConstantProgram Y w (w.x*hOf Y (sectionT Y {w with x:=0})) (finiteBiScalar δ)) i+
    jetRead Y (secS Y w) i=0 at a
  change jetRead Y (finiteConstantProgram Y z (z.x*hOf Y (sectionT Y {z with x:=0})) 0) i+
    jetRead Y (secS Y z) i=0 at b
  change jetRead Y (finiteConstantProgram Y w (w.x*hOf Y (sectionT Y {w with x:=0})) (finiteBiScalar δ)) i-
    jetRead Y (finiteConstantProgram Y z (z.x*hOf Y (sectionT Y {z with x:=0})) 0) i+
    (jetRead Y (secS Y w) i-jetRead Y (secS Y z) i)=0
  linear_combination a-b

#print axioms jetMark
#print axioms jetCut
#print axioms jetLower
#print axioms jet_pair_read
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
