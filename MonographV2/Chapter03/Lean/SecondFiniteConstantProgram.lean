import SecondFiniteLowProgram
import SecondOriginalConstantShift

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 700000
variable {R S:Type} [CommRing R] [Nontrivial R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Original low-row intercept and exact slope with c=0,1, not a
formal derivative in an unrelated polynomial. -/
def finiteLowSlope (Y:R[X]) (w:RowInput R) (e:R):R[X]:=
  finiteLowProgram Y {w with c:=1} e-finiteLowProgram Y {w with c:=0} e

def finiteConstantProgram (Y:R[X]) (w:RowInput R) (e δ:R):R[X]:=
  C δ*finiteLowProgram Y {w with c:=0} e+finiteLowSlope Y w e

/-- The original true c-affine identity on every actual low row gives
the exact denominator-cleared constant-pole equation. The physical e is
x*h as in the original monic program. -/
theorem finiteConstantProgram_actual {Y:R[X]} (hy:Centered Y 32) (w:RowInput R)
    (δ:R) (hδ:δ*w.c=1) (j:ℕ) (hj:4<j∨j=3) (hz:(secRsub Y w).coeff j=0):
    let e:=w.x*hOf Y (sectionT Y {w with x:=0})
    (finiteConstantProgram Y w e δ).coeff j=0:=by
  dsimp only
  let e:=w.x*hOf Y (sectionT Y {w with x:=0})
  let w0:RowInput R:={w with c:=0}
  let w1:RowInput R:={w with c:=1}
  have h0:(finiteLowProgram Y w0 e).coeff j=(secRsub Y w0).coeff j:=finiteLowProgram_actual hy w0 j hj
  have h1:(finiteLowProgram Y w1 e).coeff j=(secRsub Y w1).coeff j:=finiteLowProgram_actual hy w1 j hj
  have ha:=actual_original_low_c_affine hy w j hj
  have hb:=actual_original_low_c_affine hy w1 j hj
  let P:=pOf Y (secD Y w0)
  let C8:=secC Y w
  have ha':(secRsub Y w0).coeff j-w.c*(P.coeff j-P.coeff 8*C8.coeff j)=0:=by
    exact ha.symm.trans hz
  have hb':(secRsub Y w1).coeff j=(secRsub Y w0).coeff j-1*(P.coeff j-P.coeff 8*C8.coeff j):=hb
  unfold finiteConstantProgram finiteLowSlope
  simp only [coeff_add,coeff_sub,coeff_C_mul]
  rw [h0,h1,hb']
  linear_combination δ*ha' + (P.coeff j-P.coeff 8*C8.coeff j)*hδ

/-- Every selected constant-pole expression is computed by the original
monic program under the original scalar map, including the slope. -/
theorem finiteConstantProgram_map (φ:R→+*S) {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) (e δ:R):
    (finiteConstantProgram Y w e δ).map φ=
      finiteConstantProgram (Y.map φ) (mapRowInput φ w) (φ e) (φ δ):=by
  unfold finiteConstantProgram finiteLowSlope
  simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,
    finiteLowProgram_map φ hy,mapRowInput,map_zero,map_one]

/-- The constant-pole expression belongs to exactly the same four-color
grade as the original bounded low rows. -/
theorem finiteConstantProgram_good (g:Grade R) (rat0:∀ q:ℚ,g.pure 0 (algebraMap ℚ R q))
    {Y:R[X]} (hy:Centered Y 32) (hY:g.Good Y) (w:RowInput R) (e δ:R)
    (ha:g.pure 10 w.a) (hb:g.pure 9 w.b) (hd:g.pure 8 w.d)
    (hf:g.pure 6 w.f) (hg:g.pure 5 w.g) (he:g.pure 3 e) (ht:g.pure 0 w.t)
    (hs:g.pure 2 w.s) (hr:g.pure 1 w.r) (hδ:g.pure 0 δ):g.Good (finiteConstantProgram Y w e δ):=by
  have h0:g.Good (finiteLowProgram Y {w with c:=0} e):=
    finiteLowProgram_good g rat0 hy hY _ e ha hb hd hf hg he ht (g.zero 0) hs hr
  have h1:g.Good (finiteLowProgram Y {w with c:=1} e):=
    finiteLowProgram_good g rat0 hy hY _ e ha hb hd hf hg he ht g.one hs hr
  unfold finiteConstantProgram finiteLowSlope
  exact g.good_add (g.good_mul (g.constant hδ) h0) (g.good_sub h1 h0)

#print axioms finiteConstantProgram_actual
#print axioms finiteConstantProgram_map
#print axioms finiteConstantProgram_good
end
end MultiplicationBudget.BRowBridge
