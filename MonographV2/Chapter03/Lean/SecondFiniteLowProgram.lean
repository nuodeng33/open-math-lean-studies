import SecondFiniteGradedLow
import SixthActualNumeratorSource

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1400000
variable {R S:Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]
  [CommRing S] [Nontrivial S] [Algebra ℚ S]

/-- The true low remainder program with e=x*h supplied as an independent
mixed input. This removes x,u only in the seven original rows which do
not see the lower coefficients of C8. -/
def finiteLowT (Y:R[X]) (w:RowInput R) (e:R):R[X]:=
  sectionT Y {w with x:=0}+C (-half e)*X^3

def finiteLowD (Y:R[X]) (w:RowInput R) (e:R):R[X]:=
  dFactor (finiteLowT Y w e) (wOf Y (finiteLowT Y w e)) w.t w.c w.s w.r

def finiteLowProgram (Y:R[X]) (w:RowInput R) (e:R):R[X]:=
  let T:=finiteLowT Y w e
  let R0:=Y%ₘfiniteLowD Y w e
  R0-C (R0.coeff 8)*vOf Y T

theorem finiteLowT_center (Y:R[X]) (w:RowInput R) (e:R):Centered (finiteLowT Y w e) 12:=by
  unfold finiteLowT
  exact (section_center Y {w with x:=0}).add (by have h:=monomial_bound (-half e) 3;omega)

theorem finiteLowD_center {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) (e:R):
    Centered (finiteLowD Y w e) 12:=
  dFactor_center (finiteLowT_center Y w e) (w_top hy (finiteLowT_center Y w e)) _ _ _ _

/-- Exact original equation, without any integrality or size conditions. -/
theorem finiteLowProgram_actual {Y:R[X]} (hy:Centered Y 32) (w:RowInput R)
    (j:ℕ) (hj:4<j∨j=3):
    (finiteLowProgram Y w (w.x*hOf Y (sectionT Y {w with x:=0}))).coeff j=
      (secRsub Y w).coeff j:=by
  have hT:finiteLowT Y w (w.x*hOf Y (sectionT Y {w with x:=0}))=sectionT Y w:=by
    rw [actual_original_x_section hy w]
    unfold finiteLowT
    rw [map_neg]
    ring
  have hD:finiteLowD Y w (w.x*hOf Y (sectionT Y {w with x:=0}))=secD Y w:=by
    unfold finiteLowD secD secW
    rw [hT]
  unfold finiteLowProgram secRsub secBeta secR
  simp only [hT,hD,coeff_sub,coeff_C_mul,finite_low_selected_C_coeff w j hj,secV]

omit [Nontrivial S] in
/-- The actual bounded low expression is natural under any scalar map,
including evaluation at the true direction scale and a map to dual residues. -/
theorem finiteLowT_map (φ:R→+*S) {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) (e:R):
    (finiteLowT Y w e).map φ=finiteLowT (Y.map φ) (mapRowInput φ w) (φ e):=by
  have h:φ (-half e)= -half (φ e):=by rw [map_neg,half,half,map_mul,map_algebra_rat]
  unfold finiteLowT
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    actual_section_map φ hy,mapRowInput_zero_x,h]

omit [Nontrivial S] in
theorem finiteLowD_map (φ:R→+*S) {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) (e:R):
    (finiteLowD Y w e).map φ=finiteLowD (Y.map φ) (mapRowInput φ w) (φ e):=by
  simp only [finiteLowD,actual_dFactor_scalar_map,actual_w_map φ hy (finiteLowT_center Y w e),
    finiteLowT_map φ hy,mapRowInput]

omit [Nontrivial S] in
theorem finiteLowProgram_map (φ:R→+*S) {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) (e:R):
    (finiteLowProgram Y w e).map φ=finiteLowProgram (Y.map φ) (mapRowInput φ w) (φ e):=by
  have hR:(Y%ₘfiniteLowD Y w e).map φ=Y.map φ%ₘfiniteLowD (Y.map φ) (mapRowInput φ w) (φ e):=by
    rw [map_modByMonic φ (finiteLowD_center hy w e).monic,finiteLowD_map φ hy]
  have hV:(vOf Y (finiteLowT Y w e)).map φ=vOf (Y.map φ) (finiteLowT (Y.map φ) (mapRowInput φ w) (φ e)):=by
    rw [actual_v_map φ (finiteLowT_center Y w e),finiteLowT_map φ hy]
  have hβ:φ ((Y%ₘfiniteLowD Y w e).coeff 8)=(Y.map φ%ₘfiniteLowD (Y.map φ) (mapRowInput φ w) (φ e)).coeff 8:=by
    rw [←coeff_map,hR]
  simp only [finiteLowProgram,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,hβ,hR,hV]

/-- Complete graded low remainder, for the true independent mixed input.
Works with a grade that records divisibility by the formal scale parameter,
so no expanded direction monomial list is required. -/
theorem finiteLowProgram_good (g:Grade R) (rat0:∀ q:ℚ,g.pure 0 (algebraMap ℚ R q))
    {Y:R[X]} (hy:Centered Y 32) (hY:g.Good Y) (w:RowInput R) (e:R)
    (ha:g.pure 10 w.a) (hb:g.pure 9 w.b) (hd:g.pure 8 w.d)
    (hf:g.pure 6 w.f) (hg:g.pure 5 w.g) (he:g.pure 3 e)
    (ht:g.pure 0 w.t) (hc:g.pure 0 w.c) (hs:g.pure 2 w.s) (hr:g.pure 1 w.r):
    g.Good (finiteLowProgram Y w e):=by
  have hT:g.Good (finiteLowT Y w e):=by
    unfold finiteLowT
    apply g.good_add (finite_high_section_zero_good g rat0 hy hY {w with x:=0} ha hb hd hf hg rfl)
    apply g.mono
    unfold half
    exact g.neg (g.mul (rat0 (1/2)) he)
  have hx:=finite_high_graded_div g hy (finiteLowT_center Y w e) hY hT
  have hV:=hx.1
  have hW:=hx.2.2.1
  have hD:g.Good (finiteLowD Y w e):=by
    unfold finiteLowD dFactor
    exact g.good_add (g.good_add (g.good_add (g.good_add hT (g.good_mul (g.constant ht) hW))
      (g.mono hs)) (by simpa only [pow_one] using g.mono hr)) (g.constant hc)
  have hDc:=finiteLowD_center hy w e
  have h12:(finiteLowD Y w e).natDegree%4=0:=by rw [hDc.degree]
  have hR:g.Good (Y%ₘfiniteLowD Y w e):=(g.good_div_mod Y _ hY hD hDc.monic h12).2
  have hβ:g.pure 0 ((Y%ₘfiniteLowD Y w e).coeff 8):=g.period (by decide) (hR 8)
  exact g.good_sub hR (g.good_mul (g.constant hβ) hV)

#print axioms finiteLowProgram_actual
#print axioms finiteLowProgram_map
#print axioms finiteLowProgram_good
end
end MultiplicationBudget.BRowBridge
