import SecondFiniteGradedHigh
import SixthOriginalSourceNatural

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB MultiplicationBudget.StagesB
noncomputable section
variable {R S:Type} [CommRing R] [Nontrivial R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
set_option maxHeartbeats 1000000

/-- Exact original h0,h1,H readouts of the undisplaced section; H is 3*hOf. -/
def finiteHighTriple (Y:R[X]) (w:RowInput R):Fin 3→R:=
  let T:=sectionT Y {w with x:=0}
  let W:=wOf Y T
  ![(pOf Y T).coeff 7,(lOf Y T).coeff 3-W.coeff 2*w.g-W.coeff 1*w.f,3*hOf Y T]

theorem finiteHighTriple_good (g:Grade R) (rat0:∀ q:ℚ,g.pure 0 (algebraMap ℚ R q))
    {Y:R[X]} (hy:Centered Y 32) (hY:g.Good Y) (w:RowInput R)
    (ha:g.pure 10 w.a) (hb:g.pure 9 w.b) (hd:g.pure 8 w.d)
    (hf:g.pure 6 w.f) (hg:g.pure 5 w.g):∀ i:Fin 3,g.pure 3 (finiteHighTriple Y w i):=by
  let z:RowInput R:={w with x:=0}
  let T:=sectionT Y z
  let W:=wOf Y T
  let V:=vOf Y T
  have ht:=finite_high_section_zero_good g rat0 hy hY z ha hb hd hf hg rfl
  have H:=finite_high_graded_div g hy (section_center Y z) hY ht
  have H0:=finite_high_section_mixed g rat0 hy hY z ha hb hd hf hg rfl
  have H6:g.pure 3 (V.coeff 6*W.coeff 1):=g.period (i:=7) (j:=3) (by decide) (g.mul (H.1 6) (H.2.2.1 1))
  have H5:g.pure 3 (V.coeff 5*W.coeff 2):=g.period (i:=7) (j:=3) (by decide) (g.mul (H.1 5) (H.2.2.1 2))
  have H2:g.pure 0 (2:R):=by rw [←map_ofNat (algebraMap ℚ R) 2];exact rat0 2
  have H3:g.pure 0 (3:R):=by rw [←map_ofNat (algebraMap ℚ R) 3];exact rat0 3
  have hW:g.pure 3 (2*W.coeff 2*W.coeff 1):=g.mul (i:=2) (j:=1) (g.mul (i:=0) (j:=2) H2 (H.2.2.1 2)) (H.2.2.1 1)
  have hh:g.pure 3 (hOf Y T):=by
    unfold hOf
    simpa only [sub_eq_add_neg] using g.add (g.add (g.add (H.1 3) (g.neg H6)) (g.neg H5)) hW
  intro i
  fin_cases i
  · exact H0.1
  · exact H0.2
  · exact g.mul (i:=0) (j:=3) H3 hh

theorem finiteHighTriple_map (φ:R→+*S) {Y:R[X]} (hy:Centered Y 32) (w:RowInput R) (i:Fin 3):
    φ (finiteHighTriple Y w i)=finiteHighTriple (Y.map φ) (mapRowInput φ w) i:=by
  let z:RowInput R:={w with x:=0}
  let T:=sectionT Y z
  let z':RowInput S:={mapRowInput φ w with x:=0}
  let T':=sectionT (Y.map φ) z'
  have hT:T.map φ=T':=by
    unfold T T' z z';rw [actual_section_map φ hy,mapRowInput_zero_x]
  have hp:(pOf Y T).map φ=pOf (Y.map φ) T':=by rw [actual_p_map φ (section_center Y z),hT]
  have hl:(lOf Y T).map φ=lOf (Y.map φ) T':=by rw [actual_l_map φ hy (section_center Y z),hT]
  have hw:(wOf Y T).map φ=wOf (Y.map φ) T':=by rw [actual_w_map φ hy (section_center Y z),hT]
  have hv:(vOf Y T).map φ=vOf (Y.map φ) T':=by rw [actual_v_map φ (section_center Y z),hT]
  have hP (j:ℕ):φ ((pOf Y T).coeff j)=(pOf (Y.map φ) T').coeff j:=by rw [←coeff_map,hp]
  have hL (j:ℕ):φ ((lOf Y T).coeff j)=(lOf (Y.map φ) T').coeff j:=by rw [←coeff_map,hl]
  have hW (j:ℕ):φ ((wOf Y T).coeff j)=(wOf (Y.map φ) T').coeff j:=by rw [←coeff_map,hw]
  have hV (j:ℕ):φ ((vOf Y T).coeff j)=(vOf (Y.map φ) T').coeff j:=by rw [←coeff_map,hv]
  fin_cases i
  · exact hP 7
  · change φ ((lOf Y T).coeff 3-(wOf Y T).coeff 2*w.g-(wOf Y T).coeff 1*w.f)=_
    simp only [map_sub,map_mul,hL,hW,mapRowInput]
    rfl
  · change φ (3*hOf Y T)=3*hOf (Y.map φ) T'
    unfold hOf
    simp only [map_sub,map_add,map_mul,map_ofNat,hV,hW]

#print axioms finiteHighTriple_good
#print axioms finiteHighTriple_map
end
end MultiplicationBudget.BRowBridge
