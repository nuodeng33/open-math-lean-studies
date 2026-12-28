module

public import SepData
public import PertRows
public import StructureCompetition.SevenMarks.Endpoints

@[expose] public section
namespace Perturbed.Bridge
open StructureCompetition.SevenMarks
open Perturbed.Separator
open Chapter10.SevenMarkRationalCertificate
noncomputable section
def scaleR : ℝ := 2250000000000000000000000000000
def scaleU : ℝ := 211075320000073133959407159540385026531853695996698100491844250772777266871045509857868627048461419839752135000383681105088604336986273156577324639293274651680916796027514403245032699819941918193577476588134416204043393409800443969933950556258873184883230081296460064585737140029632103503399974623256733234140000000000000000000
def trow (k j : ℕ) (x : ℝ) : ℝ :=
  (entry Perturbed.Tab.reduced k j : ℝ) + x*((entry Perturbed.Tab.reduced (k+1) j : ℝ) + x*(entry Perturbed.Tab.reduced (k+2) j : ℝ))
def J (x : ℝ) : ℝ := Example.p x * Example.C₀ true x + Example.Δ true x
def den (x : ℝ) : ℝ := Example.p x * Example.A x
def redNormal (j : ℕ) (x : ℝ) : ℝ := trow 0 j x - (J x / den x) * trow 3 j x
theorem R_identity (x : ℝ) : hor cR x = scaleR * Example.R true x := by
  norm_num [cR,hor,scaleR,Example.R,Example.p,Example.A,Example.Δ,Example.C₀,Example.E₀,Example.change];ring
theorem den_ne {x : ℝ} (rx : Example.R true x=0) : den x ≠ 0 := by
  have hp : 0<Example.p x := by unfold Example.p;nlinarith [sq_nonneg (x+2/5)]
  unfold den; apply mul_ne_zero hp.ne'
  intro ha
  have hx : x*(x+2)=0 := by unfold Example.A at ha;nlinarith
  rcases mul_eq_zero.mp hx with h|h
  · subst x; norm_num [Example.R,Example.p,Example.A,Example.Δ,Example.C₀,Example.E₀,Example.change] at rx
  · have : x = -2 := by linarith
    subst x; norm_num [Example.R,Example.p,Example.A,Example.Δ,Example.C₀,Example.E₀,Example.change] at rx

set_option maxHeartbeats 4000000 in
theorem U_identity (x : ℝ) : hor cU x = scaleU * (den x * trow 0 0 x - J x * trow 3 0 x) := by
  norm_num [hor,cU,den,trow,J,scaleU,entry,Perturbed.Tab.reduced,List.getD, Example.p,Example.A,Example.Δ,Example.C₀,Example.E₀,Example.change]
  ring

set_option maxHeartbeats 4000000 in
theorem V_identity (x : ℝ) : hor cV x = scaleU * (den x * trow 0 1 x - J x * trow 3 1 x) := by
  norm_num [hor,cV,den,trow,J,scaleU,entry,Perturbed.Tab.reduced,List.getD, Example.p,Example.A,Example.Δ,Example.C₀,Example.E₀,Example.change]
  ring
end
end Perturbed.Bridge
