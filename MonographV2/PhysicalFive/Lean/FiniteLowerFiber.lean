import OriginalLowerRows
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Set
private def aa : ℝ := 753220589/91592064
private def bb (y : ℝ) : ℝ := (-30400403/183184128)*y+(2339680343/91592064)
private def cc (y : ℝ) : ℝ := (-73141106006029808849592636093284994216076542533803337449/819778431963986860444638754716413272617037376501810221056)*y^2+(-217193376963182016944819642280576786931169059589830895833/409889215981993430222319377358206636308518688250905110528)*y+(-257397707809292145218026561304084620725785751251844510695/8539358666291529796298320361629304923094139338560523136)
theorem pivot_value (y u : ℝ) : q1 y u = aa*u^2+bb y*u+cc y := by
 dsimp [q1,q0,lowerRows,tangentSlope,aa,bb,cc];ring
private theorem realSq {y : ℝ} (h : y ∈ Ioo lo hi) :
 (130163/100000:ℝ)^2 < y^2 ∧ y^2 < (130164/100000:ℝ)^2 := by
 rcases h with ⟨h1,h2⟩; unfold lo at h1;unfold hi at h2
 constructor
 · nlinarith [mul_pos (show 0 < -130163/100000-y by linarith) (show 0 < 130163/100000-y by linarith)]
 · nlinarith [mul_pos (show 0 < 130164/100000+y by linarith) (show 0 < 130164/100000-y by linarith)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem more_signs {y : ℝ} (h : y ∈ Ioo lo hi) :
 finiteTest y (-41/10)<0 ∧ finiteTest y (23/25)<0 := by
 obtain ⟨hl,hu⟩ := realSq h;rcases h with ⟨h1,h2⟩;unfold lo at h1;unfold hi at h2
 constructor <;> dsimp [finiteTest,pos0,pos1,pos2,pos3] <;> linarith only [hl,hu,h1,h2]

private theorem outsideGap {y u : ℝ} (hy : y ∈ Ioo lo hi) (he : finiteTest y u = 0) :
 u < -41/10 ∨ 23/25 < u := by
 obtain ⟨a,ha,b,hb,c,hc,_,hg⟩ := three_finite_positions hy
 obtain ⟨h5,_,_,h1,_,_⟩ := finite_signs hy
 obtain ⟨h4,h9⟩ := more_signs hy
 have hcont : Continuous (finiteTest y) := by unfold finiteTest;fun_prop
 obtain ⟨a',ha',ea⟩ := intermediate_value_Ioo' (f := finiteTest y)
   (show (-5:ℝ) ≤ -41/10 by norm_num) hcont.continuousOn (show 0 ∈ Ioo (finiteTest y (-41/10)) (finiteTest y (-5)) from ⟨h4,h5⟩)
 obtain ⟨b',hb',eb⟩ := intermediate_value_Ioo (f := finiteTest y)
   (show (23/25:ℝ) ≤ 1 by norm_num) hcont.continuousOn (show 0 ∈ Ioo (finiteTest y (23/25)) (finiteTest y 1) from ⟨h9,h1⟩)
 have hAA : a' = a := by rcases (hg _).mp ea with eq|eq|eq;exact eq;linarith [ha'.2,hb.1];linarith [ha'.2,hc.1]
 have hBB : b' = b := by rcases (hg _).mp eb with eq|eq|eq;linarith [ha.2,hb'.1];exact eq;linarith [hb'.2,hc.1]
 rcases (hg u).mp he with t|t|t
 · rw [t,←hAA];exact Or.inl ha'.2
 · rw [t,←hBB];exact Or.inr hb'.1
 · rw [t];right;linarith [hc.1]

set_option maxRecDepth 8000 in
theorem pivot_positive {y u : ℝ} (h : y ∈ Ioo lo hi) (he : finiteTest y u=0) : 0 < q1 y u := by
 obtain ⟨hl,hu⟩ := realSq h
 have hn := outsideGap h he
 rcases h with ⟨h1,h2⟩; unfold lo at h1; unfold hi at h2
 have hA : 0 < aa := by norm_num [aa]
 have id (k : ℝ) : q1 y u = (aa*k^2+bb y*k+cc y)+(2*aa*k+bb y)*(u-k)+aa*(u-k)^2 := by rw [pivot_value];ring
 rcases hn with leftSide|rightSide
 · rw [id (-41/10)]
   have base : 0 < aa*(-41/10)^2 + bb y*(-41/10) + cc y := by dsimp [aa,bb,cc]; linarith only [hl,hu,h1,h2]
   have der : 2*aa*(-41/10)+bb y < 0 := by dsimp [aa,bb]; linarith only [h1,h2]
   have m := mul_pos_of_neg_of_neg der (sub_neg.mpr leftSide)
   linarith only [base,m,mul_nonneg hA.le (sq_nonneg (u-(-41/10)))]
 · rw [id (23/25)]
   have base : 0 < aa*(23/25)^2 + bb y*(23/25) + cc y := by dsimp [aa,bb,cc]; linarith only [hl,hu,h1,h2]
   have der : 0 < 2*aa*(23/25)+bb y := by dsimp [aa,bb]; linarith only [h1,h2]
   have m := mul_pos der (sub_pos.mpr rightSide)
   linarith only [base,m,mul_nonneg hA.le (sq_nonneg (u-23/25))]

/-- Every reduced finite mark actually solves both original lower equations,
with a unique auxiliary arm coordinate. -/
theorem finite_lower_fiber {y u x : ℝ} (hy : y ∈ Ioo lo hi) (hPhi : Phi y=0) :
 ((lowerRows y u x).1 = 0 ∧ (lowerRows y u x).2 = 0) ↔
 (finiteTest y u = 0 ∧ x = y - q0 y u / q1 y u) := by
 constructor
 · rintro ⟨hf,hq⟩
   have e := raw_solution_implies_finite hPhi hf hq
   refine ⟨e,?_⟩
   have t := (lower_rows_taylor y u (x-y)).2
   rw [show y+(x-y)=x by ring,hq] at t
   field_simp [ne_of_gt (pivot_positive hy e)]; linarith only [t]
 · rintro ⟨e,rfl⟩
   have hn := ne_of_gt (pivot_positive hy e)
   have t := lower_rows_taylor y u (-(q0 y u / q1 y u))
   rw [← sub_eq_add_neg] at t
   rw [t.1,t.2]
   have hsum : elim y u=0 := (lift_eliminant y u hPhi).trans e
   unfold elim at hsum
   constructor
   · field_simp [hn];linear_combination hsum
   · field_simp [hn];ring

#print axioms finite_lower_fiber
#print axioms pivot_positive
end
end StructureCompetition.Physical45.CompensationRoots

