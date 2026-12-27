module
public import Ch4Geom.M015

-- Source DropUnion.WireTranslationRows
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

abbrev WRow := Fin 8→ℝ

def wunit (i:Fin 8) : WRow := Pi.single i 1

def wEval (G:Fin 8→ℝ[X]) (r:WRow) : ℝ[X] := ∑ j:Fin 8,C (r j)*G j

lemma wEval_add (G:Fin 8→ℝ[X]) (r s:WRow) : wEval G (r+s)=wEval G r+wEval G s := by
  unfold wEval
  simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
lemma wEval_smul (G:Fin 8→ℝ[X]) (r:WRow) (c:ℝ) : wEval G (c • r)=C c*wEval G r := by
  unfold wEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]
lemma wEval_sub (G:Fin 8→ℝ[X]) (r s:WRow) : wEval G (r-s)=wEval G r-wEval G s := by
  unfold wEval
  simp only [Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
lemma wEval_unit (G:Fin 8→ℝ[X]) (i:Fin 8) : wEval G (wunit i)=G i := by
  unfold wEval
  rw [Finset.sum_eq_single i]
  · simp [wunit]
  · intro j _ hj; simp [wunit,Pi.single_eq_of_ne hj]
  · simp

def wTrim (r:WRow) : WRow := r-r 0 • wunit 0

def wCorr (k:Fin 8) (f g:WRow) : WRow := wunit k+f 0 • wTrim g+g 0 • wTrim f+(f 0*g 0) • wunit 0

/-- Exact product normalization: dropping both constants changes the product only by earlier-register rows. -/
lemma wEval_trim (G:Fin 8→ℝ[X]) (h0:G 0=1) (r:WRow) : wEval G (wTrim r)=wEval G r-C (r 0) := by
  unfold wTrim
  rw [wEval_sub,wEval_smul,wEval_unit,h0,mul_one]

lemma wEval_corr (G:Fin 8→ℝ[X]) (h0:G 0=1) (k:Fin 8) (f g:WRow)
    (hk:G k=wEval G (wTrim f)*wEval G (wTrim g)) :
    wEval G (wCorr k f g)=wEval G f*wEval G g := by
  unfold wCorr
  rw [wEval_add,wEval_add,wEval_add,wEval_unit,wEval_smul,wEval_smul,wEval_smul,wEval_unit,h0,mul_one,hk]
  simp only [wEval_trim G h0,map_mul]
  ring

def RowCap (n:Fin 8) (r:WRow) : Prop := ∀ i:Fin 8,n < i → r i=0
def RowMonic (n:Fin 8) (r:WRow) : Prop := RowCap n r ∧ r n=1

lemma rowCap_mono {r:WRow} {n m:Fin 8} (h:RowCap n r) (hm:n≤m) : RowCap m r := fun i hi=>h i (lt_of_le_of_lt hm hi)
lemma rowCap_add {r s:WRow} {n:Fin 8} (hr:RowCap n r) (hs:RowCap n s) : RowCap n (r+s) := by intro i hi; simp [hr i hi,hs i hi]
lemma rowCap_smul {r:WRow} {n:Fin 8} (hr:RowCap n r) (c:ℝ) : RowCap n (c • r) := by intro i hi; simp [hr i hi]
lemma rowCap_unit (n:Fin 8) : RowCap n (wunit n) := by intro i hi; simp [wunit,Pi.single_eq_of_ne (ne_of_gt hi)]
lemma rowCap_trim {r:WRow} {n:Fin 8} (hr:RowCap n r) : RowCap n (wTrim r) := by
  intro i hi
  have hn : (0:Fin 8) < i := lt_of_le_of_lt (by omega : (0:Fin 8)≤n) hi
  simp [wTrim,hr i hi,wunit,Pi.single_eq_of_ne (ne_of_gt hn)]
lemma rowMonic_unit (n:Fin 8) : RowMonic n (wunit n) := ⟨rowCap_unit n,by simp [wunit]⟩
lemma rowMonic_add_low {r s:WRow} {n m:Fin 8} (hr:RowMonic n r) (hs:RowCap m s) (hm:m < n) : RowMonic n (r+s) := by
  refine ⟨rowCap_add hr.1 (rowCap_mono hs hm.le),?_⟩
  simp [hr.2,hs n hm]
lemma rowMonic_corr {f g:WRow} {n m k:Fin 8} (hf:RowCap n f) (hg:RowCap m g) (hn:n < k) (hm:m < k) : RowMonic k (wCorr k f g) := by
  have h0 : (0:Fin 8) < k := lt_of_le_of_lt (by omega : (0:Fin 8)≤m) hm
  unfold wCorr
  exact rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_unit k) (rowCap_smul (rowCap_trim hg) _) hm)
    (rowCap_smul (rowCap_trim hf) _) hn) (rowCap_smul (rowCap_unit 0) _) h0

#print axioms wEval_corr
#print axioms rowMonic_corr
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.WireTranslationTop
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
lemma wEval_top2 (G:Fin 8→ℝ[X]) (h0:G 0=1) (r:WRow) (hr:RowMonic 2 r) :
    wEval G (wTrim r)=G 2+C (r 1)*G 1 := by
  rw [wEval_trim G h0]; unfold wEval
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (C (r 0)*G 0+(C (r 1)*G 1+(C (r 2)*G 2+(C (r 3)*G 3+(C (r 4)*G 4+(C (r 5)*G 5+(C (r 6)*G 6+(C (r 7)*G 7+0))))))))-C (r 0)=G 2+C (r 1)*G 1
  rw [h0, hr.2, hr.1 3 (by decide), hr.1 4 (by decide), hr.1 5 (by decide), hr.1 6 (by decide), hr.1 7 (by decide), map_zero, map_one]
  ring

lemma wEval_top3 (G:Fin 8→ℝ[X]) (h0:G 0=1) (r:WRow) (hr:RowMonic 3 r) :
    wEval G (wTrim r)=G 3+C (r 1)*G 1+C (r 2)*G 2 := by
  rw [wEval_trim G h0]; unfold wEval
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (C (r 0)*G 0+(C (r 1)*G 1+(C (r 2)*G 2+(C (r 3)*G 3+(C (r 4)*G 4+(C (r 5)*G 5+(C (r 6)*G 6+(C (r 7)*G 7+0))))))))-C (r 0)=G 3+C (r 1)*G 1+C (r 2)*G 2
  rw [h0, hr.2, hr.1 4 (by decide), hr.1 5 (by decide), hr.1 6 (by decide), hr.1 7 (by decide), map_zero, map_one]
  ring

lemma wEval_top4 (G:Fin 8→ℝ[X]) (h0:G 0=1) (r:WRow) (hr:RowMonic 4 r) :
    wEval G (wTrim r)=G 4+C (r 1)*G 1+C (r 2)*G 2+C (r 3)*G 3 := by
  rw [wEval_trim G h0]; unfold wEval
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (C (r 0)*G 0+(C (r 1)*G 1+(C (r 2)*G 2+(C (r 3)*G 3+(C (r 4)*G 4+(C (r 5)*G 5+(C (r 6)*G 6+(C (r 7)*G 7+0))))))))-C (r 0)=G 4+C (r 1)*G 1+C (r 2)*G 2+C (r 3)*G 3
  rw [h0, hr.2, hr.1 5 (by decide), hr.1 6 (by decide), hr.1 7 (by decide), map_zero, map_one]
  ring

lemma wEval_top5 (G:Fin 8→ℝ[X]) (h0:G 0=1) (r:WRow) (hr:RowMonic 5 r) :
    wEval G (wTrim r)=G 5+C (r 1)*G 1+C (r 2)*G 2+C (r 3)*G 3+C (r 4)*G 4 := by
  rw [wEval_trim G h0]; unfold wEval
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (C (r 0)*G 0+(C (r 1)*G 1+(C (r 2)*G 2+(C (r 3)*G 3+(C (r 4)*G 4+(C (r 5)*G 5+(C (r 6)*G 6+(C (r 7)*G 7+0))))))))-C (r 0)=G 5+C (r 1)*G 1+C (r 2)*G 2+C (r 3)*G 3+C (r 4)*G 4
  rw [h0, hr.2, hr.1 6 (by decide), hr.1 7 (by decide), map_zero, map_one]
  ring

lemma wEval_top6 (G:Fin 8→ℝ[X]) (h0:G 0=1) (r:WRow) (hr:RowMonic 6 r) :
    wEval G (wTrim r)=G 6+C (r 1)*G 1+C (r 2)*G 2+C (r 3)*G 3+C (r 4)*G 4+C (r 5)*G 5 := by
  rw [wEval_trim G h0]; unfold wEval
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  change (C (r 0)*G 0+(C (r 1)*G 1+(C (r 2)*G 2+(C (r 3)*G 3+(C (r 4)*G 4+(C (r 5)*G 5+(C (r 6)*G 6+(C (r 7)*G 7+0))))))))-C (r 0)=G 6+C (r 1)*G 1+C (r 2)*G 2+C (r 3)*G 3+C (r 4)*G 4+C (r 5)*G 5
  rw [h0, hr.2, hr.1 7 (by decide), map_zero, map_one]
  ring

#print axioms wEval_top6
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.BWireTranslationData
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 1000000

def bRow0 (_t:ℝ) : WRow := wunit 0
def bRow1 (t:ℝ) : WRow := wunit 1+t • wunit 0
def bRow2 (t:ℝ) : WRow := wunit 2+(2*t) • wunit 1+t^2 • wunit 0

lemma bRow0_monic (t:ℝ) : RowMonic 0 (bRow0 t) := rowMonic_unit 0
lemma bRow1_monic (t:ℝ) : RowMonic 1 (bRow1 t) := rowMonic_add_low (rowMonic_unit 1) (rowCap_smul (rowCap_unit 0) _) (by decide)
lemma bRow2_monic (t:ℝ) : RowMonic 2 (bRow2 t) := rowMonic_add_low (rowMonic_add_low (rowMonic_unit 2) (rowCap_smul (rowCap_unit 1) _) (by decide)) (rowCap_smul (rowCap_unit 0) _) (by decide)

def bF3L (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow2 t+(p 0) • (bRow1 t)
lemma bF3L_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 2 (bF3L t p) := rowMonic_add_low (bRow2_monic t) (rowCap_smul (bRow1_monic t).1 _) (by decide)

def bF3R (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow2 t+(p 1) • (bRow1 t)
lemma bF3R_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 2 (bF3R t p) := rowMonic_add_low (bRow2_monic t) (rowCap_smul (bRow1_monic t).1 _) (by decide)
def bRow3 (t:ℝ) (p:Fin 35→ℝ) : WRow := wCorr 3 (bF3L t p) (bF3R t p)
lemma bRow3_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 3 (bRow3 t p) := rowMonic_corr (bF3L_monic t p).1 (bF3R_monic t p).1 (by decide) (by decide)

def bF4L (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow3 t p+(p 2) • (bRow1 t)+(p 3) • (bRow2 t)
lemma bF4L_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 3 (bF4L t p) := rowMonic_add_low (rowMonic_add_low (bRow3_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)

def bF4R (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow3 t p+(p 4) • (bRow1 t)+(p 5) • (bRow2 t)
lemma bF4R_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 3 (bF4R t p) := rowMonic_add_low (rowMonic_add_low (bRow3_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)
def bRow4 (t:ℝ) (p:Fin 35→ℝ) : WRow := wCorr 4 (bF4L t p) (bF4R t p)
lemma bRow4_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 4 (bRow4 t p) := rowMonic_corr (bF4L_monic t p).1 (bF4R_monic t p).1 (by decide) (by decide)

def bF5L (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow3 t p+(p 6) • (bRow1 t)+(p 7) • (bRow2 t)
lemma bF5L_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 3 (bF5L t p) := rowMonic_add_low (rowMonic_add_low (bRow3_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)

def bF5R (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow4 t p+(p 8) • (bRow1 t)+(p 9) • (bRow2 t)+(p 10) • (bRow3 t p)
lemma bF5R_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 4 (bF5R t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (bRow4_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)
def bRow5 (t:ℝ) (p:Fin 35→ℝ) : WRow := wCorr 5 (bF5L t p) (bF5R t p)
lemma bRow5_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 5 (bRow5 t p) := rowMonic_corr (bF5L_monic t p).1 (bF5R_monic t p).1 (by decide) (by decide)

def bF6L (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow4 t p+(p 11) • (bRow1 t)+(p 12) • (bRow2 t)+(p 13) • (bRow3 t p)
lemma bF6L_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 4 (bF6L t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (bRow4_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)

def bF6R (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow5 t p+(p 14) • (bRow1 t)+(p 15) • (bRow2 t)+(p 16) • (bRow3 t p)+(p 17) • (bRow4 t p)
lemma bF6R_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 5 (bF6R t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (bRow5_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)) (rowCap_smul (bRow4_monic t p).1 _) (by decide)
def bRow6 (t:ℝ) (p:Fin 35→ℝ) : WRow := wCorr 6 (bF6L t p) (bF6R t p)
lemma bRow6_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 6 (bRow6 t p) := rowMonic_corr (bF6L_monic t p).1 (bF6R_monic t p).1 (by decide) (by decide)

def bF7L (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow5 t p+(p 18) • (bRow1 t)+(p 19) • (bRow2 t)+(p 20) • (bRow3 t p)+(p 21) • (bRow4 t p)
lemma bF7L_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 5 (bF7L t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (bRow5_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)) (rowCap_smul (bRow4_monic t p).1 _) (by decide)

def bF7R (t:ℝ) (p:Fin 35→ℝ) : WRow := bRow6 t p+(p 22) • (bRow1 t)+(p 23) • (bRow2 t)+(p 24) • (bRow3 t p)+(p 25) • (bRow4 t p)+(p 26) • (bRow5 t p)
lemma bF7R_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 6 (bF7R t p) := rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (rowMonic_add_low (bRow6_monic t p) (rowCap_smul (bRow1_monic t).1 _) (by decide)) (rowCap_smul (bRow2_monic t).1 _) (by decide)) (rowCap_smul (bRow3_monic t p).1 _) (by decide)) (rowCap_smul (bRow4_monic t p).1 _) (by decide)) (rowCap_smul (bRow5_monic t p).1 _) (by decide)
def bRow7 (t:ℝ) (p:Fin 35→ℝ) : WRow := wCorr 7 (bF7L t p) (bF7R t p)
lemma bRow7_monic (t:ℝ) (p:Fin 35→ℝ) : RowMonic 7 (bRow7 t p) := rowMonic_corr (bF7L_monic t p).1 (bF7R_monic t p).1 (by decide) (by decide)

/-- Explicit original 35-slot B wire transformation; only 27 actual gate parameters are active. -/
def bTranslatedParams (t:ℝ) (p:Fin 35→ℝ) : Fin 35→ℝ := fun i=>match i.val with
  | 0=>bF3L t p 1
  | 1=>bF3R t p 1
  | 2=>bF4L t p 1
  | 3=>bF4L t p 2
  | 4=>bF4R t p 1
  | 5=>bF4R t p 2
  | 6=>bF5L t p 1
  | 7=>bF5L t p 2
  | 8=>bF5R t p 1
  | 9=>bF5R t p 2
  | 10=>bF5R t p 3
  | 11=>bF6L t p 1
  | 12=>bF6L t p 2
  | 13=>bF6L t p 3
  | 14=>bF6R t p 1
  | 15=>bF6R t p 2
  | 16=>bF6R t p 3
  | 17=>bF6R t p 4
  | 18=>bF7L t p 1
  | 19=>bF7L t p 2
  | 20=>bF7L t p 3
  | 21=>bF7L t p 4
  | 22=>bF7R t p 1
  | 23=>bF7R t p 2
  | 24=>bF7R t p 3
  | 25=>bF7R t p 4
  | 26=>bF7R t p 5
  | _=>0

def bTranslatedRows (t:ℝ) (p:Fin 35→ℝ) : Fin 8→WRow := ![bRow0 t,bRow1 t,bRow2 t,bRow3 t p,bRow4 t p,bRow5 t p,bRow6 t p,bRow7 t p]

lemma bTranslatedRows_monic (t:ℝ) (p:Fin 35→ℝ) (i:Fin 8) : RowMonic i (bTranslatedRows t p i) := by
  fin_cases i
  · exact bRow0_monic t
  · exact bRow1_monic t
  · exact bRow2_monic t
  · exact bRow3_monic t p
  · exact bRow4_monic t p
  · exact bRow5_monic t p
  · exact bRow6_monic t p
  · exact bRow7_monic t p

#print axioms bTranslatedRows_monic
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.BWireTranslationExact
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 1000000

def bOldBasis (p:Fin 35→ℝ) : Fin 8→ℝ[X] := wirePolyBasis35 .product20 p
def bNewBasis (t:ℝ) (p:Fin 35→ℝ) : Fin 8→ℝ[X] := bOldBasis (bTranslatedParams t p)

lemma bShiftRow0 (t:ℝ) (p:Fin 35→ℝ) : (bOldBasis p 0).comp (X+C t)=wEval (bNewBasis t p) (bRow0 t) := by
  rw [bRow0,wEval_unit]; change (1:ℝ[X]).comp (X+C t)=1; exact one_comp
lemma bShiftRow1 (t:ℝ) (p:Fin 35→ℝ) : (bOldBasis p 1).comp (X+C t)=wEval (bNewBasis t p) (bRow1 t) := by
  rw [bRow1,wEval_add,wEval_smul,wEval_unit,wEval_unit]
  change (X:ℝ[X]).comp (X+C t)=X+C t*1
  rw [X_comp,mul_one]
lemma bShiftRow2 (t:ℝ) (p:Fin 35→ℝ) : (bOldBasis p 2).comp (X+C t)=wEval (bNewBasis t p) (bRow2 t) := by
  rw [bRow2,wEval_add,wEval_add,wEval_smul,wEval_smul,wEval_unit,wEval_unit,wEval_unit]
  change ((X:ℝ[X])*X).comp (X+C t)=X*X+C (2*t)*X+C (t^2)*1
  rw [mul_comp,X_comp]
  simp only [map_mul,map_pow,map_ofNat]; ring

lemma bNewGate3 (t:ℝ) (p:Fin 35→ℝ) :
    bNewBasis t p 3=wEval (bNewBasis t p) (wTrim (bF3L t p))*wEval (bNewBasis t p) (wTrim (bF3R t p)) := by
  rw [wEval_top2 _ rfl _ (bF3L_monic t p),wEval_top2 _ rfl _ (bF3R_monic t p)]
  rfl

lemma bShiftRow3 (t:ℝ) (p:Fin 35→ℝ) : (bOldBasis p 3).comp (X+C t)=wEval (bNewBasis t p) (bRow3 t p) := by
  have hOld : bOldBasis p 3=(bOldBasis p 2+C (p 0)*bOldBasis p 1)*(bOldBasis p 2+C (p 1)*bOldBasis p 1) := rfl
  rw [hOld,bRow3,wEval_corr _ rfl _ _ _ (bNewGate3 t p)]
  simp only [mul_comp,add_comp,C_comp,bF3L,bF3R,wEval_add,wEval_smul,←bShiftRow1 t p,←bShiftRow2 t p]

lemma bNewGate4 (t:ℝ) (p:Fin 35→ℝ) :
    bNewBasis t p 4=wEval (bNewBasis t p) (wTrim (bF4L t p))*wEval (bNewBasis t p) (wTrim (bF4R t p)) := by
  rw [wEval_top3 _ rfl _ (bF4L_monic t p),wEval_top3 _ rfl _ (bF4R_monic t p)]
  rfl

lemma bShiftRow4 (t:ℝ) (p:Fin 35→ℝ) : (bOldBasis p 4).comp (X+C t)=wEval (bNewBasis t p) (bRow4 t p) := by
  have hOld : bOldBasis p 4=(bOldBasis p 3+C (p 2)*bOldBasis p 1+C (p 3)*bOldBasis p 2)*(bOldBasis p 3+C (p 4)*bOldBasis p 1+C (p 5)*bOldBasis p 2) := rfl
  rw [hOld,bRow4,wEval_corr _ rfl _ _ _ (bNewGate4 t p)]
  simp only [mul_comp,add_comp,C_comp,bF4L,bF4R,wEval_add,wEval_smul,←bShiftRow1 t p,←bShiftRow2 t p,←bShiftRow3 t p]

lemma bNewGate5 (t:ℝ) (p:Fin 35→ℝ) :
    bNewBasis t p 5=wEval (bNewBasis t p) (wTrim (bF5L t p))*wEval (bNewBasis t p) (wTrim (bF5R t p)) := by
  rw [wEval_top3 _ rfl _ (bF5L_monic t p),wEval_top4 _ rfl _ (bF5R_monic t p)]
  rfl

lemma bShiftRow5 (t:ℝ) (p:Fin 35→ℝ) : (bOldBasis p 5).comp (X+C t)=wEval (bNewBasis t p) (bRow5 t p) := by
  have hOld : bOldBasis p 5=(bOldBasis p 3+C (p 6)*bOldBasis p 1+C (p 7)*bOldBasis p 2)*(bOldBasis p 4+C (p 8)*bOldBasis p 1+C (p 9)*bOldBasis p 2+C (p 10)*bOldBasis p 3) := rfl
  rw [hOld,bRow5,wEval_corr _ rfl _ _ _ (bNewGate5 t p)]
  simp only [mul_comp,add_comp,C_comp,bF5L,bF5R,wEval_add,wEval_smul,←bShiftRow1 t p,←bShiftRow2 t p,←bShiftRow3 t p,←bShiftRow4 t p]

lemma bNewGate6 (t:ℝ) (p:Fin 35→ℝ) :
    bNewBasis t p 6=wEval (bNewBasis t p) (wTrim (bF6L t p))*wEval (bNewBasis t p) (wTrim (bF6R t p)) := by
  rw [wEval_top4 _ rfl _ (bF6L_monic t p),wEval_top5 _ rfl _ (bF6R_monic t p)]
  rfl

lemma bShiftRow6 (t:ℝ) (p:Fin 35→ℝ) : (bOldBasis p 6).comp (X+C t)=wEval (bNewBasis t p) (bRow6 t p) := by
  have hOld : bOldBasis p 6=(bOldBasis p 4+C (p 11)*bOldBasis p 1+C (p 12)*bOldBasis p 2+C (p 13)*bOldBasis p 3)*(bOldBasis p 5+C (p 14)*bOldBasis p 1+C (p 15)*bOldBasis p 2+C (p 16)*bOldBasis p 3+C (p 17)*bOldBasis p 4) := rfl
  rw [hOld,bRow6,wEval_corr _ rfl _ _ _ (bNewGate6 t p)]
  simp only [mul_comp,add_comp,C_comp,bF6L,bF6R,wEval_add,wEval_smul,←bShiftRow1 t p,←bShiftRow2 t p,←bShiftRow3 t p,←bShiftRow4 t p,←bShiftRow5 t p]

lemma bNewGate7 (t:ℝ) (p:Fin 35→ℝ) :
    bNewBasis t p 7=wEval (bNewBasis t p) (wTrim (bF7L t p))*wEval (bNewBasis t p) (wTrim (bF7R t p)) := by
  rw [wEval_top5 _ rfl _ (bF7L_monic t p),wEval_top6 _ rfl _ (bF7R_monic t p)]
  rfl

lemma bShiftRow7 (t:ℝ) (p:Fin 35→ℝ) : (bOldBasis p 7).comp (X+C t)=wEval (bNewBasis t p) (bRow7 t p) := by
  have hOld : bOldBasis p 7=(bOldBasis p 5+C (p 18)*bOldBasis p 1+C (p 19)*bOldBasis p 2+C (p 20)*bOldBasis p 3+C (p 21)*bOldBasis p 4)*(bOldBasis p 6+C (p 22)*bOldBasis p 1+C (p 23)*bOldBasis p 2+C (p 24)*bOldBasis p 3+C (p 25)*bOldBasis p 4+C (p 26)*bOldBasis p 5) := rfl
  rw [hOld,bRow7,wEval_corr _ rfl _ _ _ (bNewGate7 t p)]
  simp only [mul_comp,add_comp,C_comp,bF7L,bF7R,wEval_add,wEval_smul,←bShiftRow1 t p,←bShiftRow2 t p,←bShiftRow3 t p,←bShiftRow4 t p,←bShiftRow5 t p,←bShiftRow6 t p]

 theorem bShift_wireRows (t:ℝ) (p:Fin 35→ℝ) (i:Fin 8) :
    (bOldBasis p i).comp (X+C t)=wEval (bNewBasis t p) (bTranslatedRows t p i) := by
  fin_cases i
  · exact bShiftRow0 t p
  · exact bShiftRow1 t p
  · exact bShiftRow2 t p
  · exact bShiftRow3 t p
  · exact bShiftRow4 t p
  · exact bShiftRow5 t p
  · exact bShiftRow6 t p
  · exact bShiftRow7 t p

#print axioms bShift_wireRows
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.WireTranslationSpan
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Triangular prior-register correction preserves exactly the real span. -/
theorem wEval_monic_span (G:Fin 8→ℝ[X]) (R:Fin 8→WRow) (hR:∀ i,RowMonic i (R i)) :
    Submodule.span ℝ (Set.range (fun i=>wEval G (R i)))=Submodule.span ℝ (Set.range G) := by
  let W := Submodule.span ℝ (Set.range (fun i=>wEval G (R i)))
  let V := Submodule.span ℝ (Set.range G)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    unfold wEval
    apply Submodule.sum_mem
    intro j _
    rw [←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · have hG : ∀ n:ℕ,∀ i:Fin 8,i.val=n→G i∈W := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro i hi
        have h : wEval G (R i)∈W := Submodule.subset_span ⟨i,rfl⟩
        let S := ∑ j∈Finset.univ.erase i,C (R i j)*G j
        have he : wEval G (R i)=S+G i := by
          unfold wEval S
          rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),(hR i).2,map_one,one_mul]
        have hS : S∈W := by
          unfold S
          apply Submodule.sum_mem
          intro j hj
          have hne : j≠i := (Finset.mem_erase.mp hj).1
          by_cases hjlt : j < i
          · rw [←smul_eq_C_mul]
            exact Submodule.smul_mem _ _ (ih j.val (by omega) j rfl)
          · have hjgt : i < j := lt_of_le_of_ne (le_of_not_gt hjlt) (Ne.symm hne)
            rw [(hR i).1 j hjgt,map_zero,zero_mul]
            exact Submodule.zero_mem _
        rw [he] at h
        have hsub := Submodule.sub_mem _ h hS
        have hsum : S+G i-S=G i := by abel
        rwa [hsum] at hsub
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hG i.val i rfl

/-- Exact entire six-product original B wire span is invariant under any free affine translation. -/
theorem bWire_translation_span (t:ℝ) (p:Fin 35→ℝ) :
    Submodule.map (bShiftLin t) (Submodule.span ℝ (Set.range (wirePolyBasis35 .product20 p)))=
    Submodule.span ℝ (Set.range (wirePolyBasis35 .product20 (bTranslatedParams t p))) := by
  rw [Submodule.map_span,←Set.range_comp]
  have he : (bShiftLin t) ∘ wirePolyBasis35 .product20 p=fun i=>wEval (bNewBasis t p) (bTranslatedRows t p i) := by
    funext i
    exact bShift_wireRows t p i
  rw [he]
  exact wEval_monic_span (bNewBasis t p) (bTranslatedRows t p) (bTranslatedRows_monic t p)

/-- The shift is an exact automorphism of the actual family, with no extra gate
or D0 assumptions. Every translated original B-wire span is actual again. -/
theorem bActual_wire_translation (t:ℝ) (p:Fin 35→ℝ) :
    projOfPolySpace (Submodule.map (bShiftLin t) (Submodule.span ℝ (Set.range (wirePolyBasis35 .product20 p))))∈ActualSpacesB := by
  rw [bWire_translation_span]
  let q := bTranslatedParams t p
  have he : projOfPolySpace (Submodule.span ℝ (Set.range (wirePolyBasis35 .product20 q)))=normProj25 .product20 (reparam35To25 .product20 q) := by
    unfold projOfPolySpace normProj25
    rw [span_wirePolyBasis35_eq_normPolyBasis25,Submodule.map_span,←Set.range_comp]
    exact projOfSubspace8_eq_of_basis (linearIndependent_normBasis25 .product20 _) rfl
  rw [he]
  exact bNormProj_actual _

#print axioms bWire_translation_span
#print axioms bActual_wire_translation
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.BActualTranslationProjector
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def shiftVecLin (t:ℝ) : E32→ₗ[ℝ] E32 where
  toFun := shiftVec32 t
  map_add' := shiftVec32_add t
  map_smul' c x := shiftVec32_smul t c x

lemma shiftVecLin_inj (t:ℝ) : Function.Injective (shiftVecLin t) := (shiftVec32Homeomorph t).injective

/-- Actual orthogonal projector of the affine-translated 8-space (not a similarity of matrices). -/
def affineSpaceProj (t:ℝ) (P:Mat33) : Mat33 :=
  projOfSubspace8 (Submodule.map (shiftVecLin t) (subspaceOfProj P))

lemma affineSpaceProj_basis (t:ℝ) (G:Fin 8→E32) (hG:LinearIndependent ℝ G) :
    affineSpaceProj t (projOfFrame (gramSchmidt8 G))=projOfFrame (gramSchmidt8 ((shiftVecLin t) ∘ G)) := by
  have hs := span_gramSchmidt8 hG
  unfold affineSpaceProj
  rw [subspaceOfProj_projOfFrame hs.1,hs.2,Submodule.map_span,←Set.range_comp]
  exact projOfSubspace8_eq_of_basis (hG.map' (shiftVecLin t) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj t))) rfl

lemma affineSpaceProj_subspace (t:ℝ) {P:Mat33} (hP:P∈Gr8) :
    subspaceOfProj (affineSpaceProj t P)=Submodule.map (shiftVecLin t) (subspaceOfProj P) := by
  obtain ⟨F,hF,rfl⟩ := hP
  have hG := isFrame8_linearIndependent hF
  have hs := span_gramSchmidt8 (hG.map' (shiftVecLin t) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj t)))
  unfold affineSpaceProj
  rw [subspaceOfProj_projOfFrame hF,Submodule.map_span,←Set.range_comp,projOfSubspace8_eq_of_basis (hG.map' (shiftVecLin t) (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj t))) rfl,subspaceOfProj_projOfFrame hs.1,hs.2]

theorem affineSpaceProj_actual_B (t:ℝ) {P:Mat33} (hP:P∈ActualSpacesB) : affineSpaceProj t P∈ActualSpacesB := by
  rw [actualSpacesB_eq_orderedBProj_range] at hP
  obtain ⟨w,rfl⟩ := hP
  let p := OrderedB.coefficients w 0 1
  unfold affineSpaceProj
  rw [orderedBProj_subspace]
  have he : Submodule.map (shiftVecLin t) (Submodule.span ℝ (Set.range (wireBasis35 .product20 p)))=
      Submodule.map polyToE32 (Submodule.map (bShiftLin t) (Submodule.span ℝ (Set.range (wirePolyBasis35 .product20 p)))) := by
    rw [Submodule.map_span,Submodule.map_span,Submodule.map_span,←Set.range_comp,←Set.range_comp,←Set.range_comp]
    congr 2
    funext i
    change shiftVec32 t (polyToE32 (wirePolyBasis35 .product20 p i))=polyToE32 ((wirePolyBasis35 .product20 p i).comp (X+C t))
    exact shiftVec32_poly t (hasCap_mono ((wirePolyBasis35_triangular .product20 p).2.1 i) ((wirePolyBasis35_triangular .product20 p).2.2 i).1)
  change projOfSubspace8 (Submodule.map (shiftVecLin t) (Submodule.span ℝ (Set.range (wireBasis35 .product20 p))))∈ActualSpacesB
  rw [he]
  exact bActual_wire_translation t p

#print axioms affineSpaceProj_basis
#print axioms affineSpaceProj_actual_B
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BGeneralSeam25
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
abbrev Seam25 := ℝ×Seam24

/-- Original free center and the 24 centered coordinates. The sign of
translation is chosen so that the quartic center is the first coordinate. -/
def seam25Basis (a : Seam25) : Fin 8→E32 :=
  shiftVecLin (-a.1) ∘ seam24Basis a.2
def seam25Proj (a : Seam25) : Mat33 :=
  affineSpaceProj (-a.1) (seam24Proj a.2)

theorem seam25Domain_open : IsOpen {a : Seam25 | (seam24Prefix a.2).D0_drop≠0} :=
  seam24Domain_open.preimage continuous_snd

theorem seam25Proj_frame (a : Seam25) :
    seam25Proj a=projOfFrame (gramSchmidt8 (seam25Basis a)) :=
  affineSpaceProj_basis (-a.1) (seam24Basis a.2) (genSeamBasis_independent _ _ _ _ _ _ _ _)

theorem seam25Basis_independent (a : Seam25) : LinearIndependent ℝ (seam25Basis a) :=
  (genSeamBasis_independent _ _ _ _ _ _ _ _).map' (shiftVecLin (-a.1))
    (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj (-a.1)))

theorem seam25Basis_continuousAt (a : Seam25) (hD : (seam24Prefix a.2).D0_drop≠0) :
    ContinuousAt seam25Basis a := by
  have hG : ContinuousAt (fun z : Seam25=>seam24Basis z.2) a :=
    (seam24Basis_continuousAt a.2 hD).comp continuous_snd.continuousAt
  apply continuousAt_pi.mpr
  intro i
  have hi : ContinuousAt (fun z : Seam25=>seam24Basis z.2 i) a :=
    (continuous_apply i).continuousAt.comp hG
  change ContinuousAt (fun z : Seam25=>shiftVec32 (-z.1) (seam24Basis z.2 i)) a
  exact bShift_continuousAt (fun z : Seam25=>-z.1) (fun z=>seam24Basis z.2 i) continuous_fst.neg.continuousAt hi

theorem seam25Proj_continuousAt (a : Seam25) (hD : (seam24Prefix a.2).D0_drop≠0) :
    ContinuousAt seam25Proj a := by
  let S : Set (Fin 8→E32) := Set.range seam25Basis
  have hli : ∀ G∈S,LinearIndependent ℝ G := fun G ⟨a,ha⟩=>ha ▸ seam25Basis_independent a
  have hc : ContinuousOn (fun G=>projOfFrame (gramSchmidt8 G)) S :=
    cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hli) (mapsTo_univ _ _)
  have hh := (hc _ ⟨a,rfl⟩).comp (seam25Basis_continuousAt a hD).continuousWithinAt (mapsTo_range seam25Basis univ)
  apply ((continuousWithinAt_univ _ _).mp hh).congr
  exact Eventually.of_forall (fun a=>(seam25Proj_frame a).symm)

theorem seam25Proj_actual (a : Seam25) (hD : (seam24Prefix a.2).D0_drop≠0) (hτ : a.2 11≠0) :
    seam25Proj a∈ActualSpacesB :=
  affineSpaceProj_actual_B (-a.1) (genSeamProj_actual (seam24Prefix a.2) hD _ _ _ _ hτ _ _ _)

theorem seam25Proj_closure (a : Seam25) (hD : (seam24Prefix a.2).D0_drop≠0) :
    seam25Proj a∈OmegaB := by
  by_cases hτ : a.2 11=0
  · let m : ℝ→Seam25 := fun t=>(a.1,Function.update a.2 11 t)
    have hm : Continuous m := by
      apply Continuous.prodMk continuous_const
      apply continuous_pi
      intro i
      by_cases hi : i=11
      · subst i; have hc : Continuous (fun t : ℝ=>t) := continuous_id
        simpa [m] using hc
      · simpa [m,Function.update_of_ne hi] using (continuous_const : Continuous (fun _ : ℝ=>a.2 i))
    have he : m 0=a := by
      apply Prod.ext
      · rfl
      · funext i; by_cases hi : i=11 <;> simp [m,hi,hτ]
    have hDm (t : ℝ) : (seam24Prefix (m t).2).D0_drop≠0 := by
      have hP : seam24Prefix (m t).2=seam24Prefix a.2 := by
        simp [seam24Prefix,m]
      rwa [hP]
    have hc : ContinuousAt (seam25Proj ∘ m) 0 := (seam25Proj_continuousAt (m 0) (hDm 0)).comp hm.continuousAt
    have hfr : ∃ᶠ t in 𝓝 (0:ℝ), (seam25Proj ∘ m) t∈ActualSpacesB := by
      have hnt : (𝓝[≠] (0:ℝ)).NeBot := inferInstance
      have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), (seam25Proj ∘ m) t∈ActualSpacesB := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact seam25Proj_actual (m t) (hDm t) (by simpa [m] using ht)
      exact he.frequently.filter_mono nhdsWithin_le_nhds
    have hz := mem_closure_of_frequently_of_tendsto hfr hc
    change seam25Proj a∈closure ActualSpacesB
    simpa only [Function.comp_apply,he] using hz
  · exact subset_closure (seam25Proj_actual a hD hτ)

#print axioms seam25Domain_open
#print axioms seam25Proj_continuousAt
#print axioms seam25Proj_actual
#print axioms seam25Proj_closure
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source BGeneralSeamHighReadout
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 500000

def genSeamHighLprime (p : PrefixParams) (P : ℝ[X]) : Fin 3→ℝ :=
  let R := P-T_drop p*H_drop p
  ![R.coeff 16,R.coeff 14-p.d0*R.coeff 16,R.coeff 13-p.f*R.coeff 16]

def genSeamRhoRead (p : PrefixParams) (P : ℝ[X]) : ℝ :=
  let l := genSeamHighLprime p P
  (P-T_drop p*H_drop p-T_drop p*eplusPoly (l 0) (l 1) (l 2)).coeff 11 / p.D0_drop

theorem T_eplus_high (p : PrefixParams) (a b c : ℝ) :
    (T_drop p*eplusPoly a b c).coeff 16=a ∧
    (T_drop p*eplusPoly a b c).coeff 14=p.d0*a+b ∧
    (T_drop p*eplusPoly a b c).coeff 13=p.f*a+c := by
  have he : T_drop p*eplusPoly a b c=
      C a*(T_drop p*X^4)+C b*(T_drop p*X^2)+C c*(T_drop p*X^1) := by unfold eplusPoly Q_poly S_poly; ring
  rw [he]
  simp only [coeff_add,coeff_C_mul,coeff_mul_X_pow']
  norm_num [T_drop,coeff_add,coeff_C_mul,coeff_X_pow]
  constructor <;> ring

theorem H_eplus_row11 (p : PrefixParams) (a b c : ℝ) :
    (H_drop p*eplusPoly a b c).coeff 11=0 := by
  have he : H_drop p*eplusPoly a b c=
      C a*(H_drop p*X^4)+C b*(H_drop p*X^2)+C c*(H_drop p*X^1) := by unfold eplusPoly Q_poly S_poly; ring
  rw [he]
  simp only [coeff_add,coeff_C_mul,coeff_mul_X_pow']
  norm_num [H_drop,coeff_add,coeff_C_mul,coeff_X_pow]

theorem genSeamHigh_readout (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let P := genSeamM p ρ s x τ v+q
    genSeamHighLprime p P =
      genSeamLcoords p τ v+ρ • (![1,p.h-p.delta,p.B-p.eps]:Fin 3→ℝ) ∧
      genSeamRhoRead p P=ρ := by
  intro P
  let l := genSeamLcoords p τ v
  let lp : Fin 3→ℝ := l+ρ • ![1,p.h-p.delta,p.B-p.eps]
  let W := eplusPoly (ρ*l 0) (s+ρ*l 1) (x+ρ*l 2)
  let C0 := H_drop p^2-T_drop p*K0_drop p
  let E := C ρ*C0+H_drop p*W+eplusPoly 0 s x*genSeamL p τ v+polyOf3 v+q
  have hSplit : P=T_drop p*H_drop p+T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)+E := by
    dsimp [P,genSeamM,M_B_seam_poly,genSeamL,l,lp,W,C0,E,K0_drop,eplusPoly,Q_poly,S_poly]
    simp only [Fin.isValue,map_add,map_mul,map_sub,map_one,map_zero]
    ring
  have hC0 : HasCap 12 C0 := by
    have hR := (H_sq_sub_T_K0_row11 p).1
    have he : C0=(H_drop p^2-T_drop p*K0_drop p-C (p.delta^2)*T_drop p)+C (p.delta^2)*T_drop p := by unfold C0; ring
    rw [he]
    exact hasCap_add (hasCap_mono (by decide) hR) (hasCap_C_mul _ (hasCap_T p))
  have hC011 : C0.coeff 11=p.D0_drop := by
    have hR := (H_sq_sub_T_K0_row11 p).2
    unfold C0
    rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_T_11,mul_zero,sub_zero] at hR
    rw [coeff_sub]
    exact hR
  have hW : HasCap 4 W := hasCap_eplus _ _ _
  have hL : HasCap 4 (genSeamL p τ v) := hasCap_eplus _ _ _
  have hψL : HasCap 8 (eplusPoly 0 s x*genSeamL p τ v) := hasCap_mul (hasCap_eplus _ _ _) hL
  have hq' := mem_V_sub_props p hq
  have hE : HasCap 12 E := hasCap_add (hasCap_add (hasCap_add (hasCap_add
      (hasCap_C_mul _ hC0) (hasCap_mul (hasCap_H p) hW)) (hasCap_mono (by decide) hψL))
      (hasCap_mono (by decide) (hasCap_polyOf3 v))) hq'.1
  have hE11 : E.coeff 11=ρ*p.D0_drop := by
    unfold E
    rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,hC011,H_eplus_row11,
      hψL 11 (by decide),hasCap_polyOf3 v 11 (by decide),hq'.2.1]
    ring
  have hR : P-T_drop p*H_drop p=T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)+E := by rw [hSplit]; ring
  obtain ⟨h16,h14,h13⟩ := T_eplus_high p (lp 0) (lp 1) (lp 2)
  have hLP : genSeamHighLprime p P=lp := by
    unfold genSeamHighLprime
    rw [hR]
    simp only [coeff_add,h16,h14,h13,hE 16 (by decide),hE 14 (by decide),hE 13 (by decide),add_zero]
    ext i; fin_cases i <;> simp
  refine ⟨hLP,?_⟩
  unfold genSeamRhoRead
  rw [hLP,hR]
  change ((T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)+E-T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)).coeff 11/p.D0_drop)=ρ
  have he : T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)+E-T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)=E := by abel
  rw [he,hE11]
  exact mul_div_cancel_right₀ _ hD

#print axioms genSeamHigh_readout
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8

-- Source BGeneralSeamHighGeneral
section PhysicalPart9
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 500000
theorem genSeamHigh_general (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ a s x : ℝ) (l v : Fin 3→ℝ) (q : ℝ[X]) (hq : q∈V_sub p) :
    let P := M_B_seam_poly p ρ (eplusPoly a s x) (eplusPoly (l 0) (l 1) (l 2)) (polyOf3 v)+q
    genSeamHighLprime p P =
      l+ρ • (![1,p.h-p.delta,p.B-p.eps]:Fin 3→ℝ) ∧
      genSeamRhoRead p P=ρ := by
  intro P
  let lp : Fin 3→ℝ := l+ρ • ![1,p.h-p.delta,p.B-p.eps]
  let W := eplusPoly (a+ρ*l 0) (s+ρ*l 1) (x+ρ*l 2)
  let C0 := H_drop p^2-T_drop p*K0_drop p
  let E := C ρ*C0+H_drop p*W+eplusPoly a s x*eplusPoly (l 0) (l 1) (l 2)+polyOf3 v+q
  have hSplit : P=T_drop p*H_drop p+T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)+E := by
    dsimp [P,M_B_seam_poly,lp,W,C0,E,K0_drop,eplusPoly,Q_poly,S_poly]
    simp only [Fin.isValue,map_add,map_mul,map_sub,map_one]
    ring
  have hC0 : HasCap 12 C0 := by
    have hR := (H_sq_sub_T_K0_row11 p).1
    have he : C0=(H_drop p^2-T_drop p*K0_drop p-C (p.delta^2)*T_drop p)+C (p.delta^2)*T_drop p := by unfold C0; ring
    rw [he]
    exact hasCap_add (hasCap_mono (by decide) hR) (hasCap_C_mul _ (hasCap_T p))
  have hC011 : C0.coeff 11=p.D0_drop := by
    have hR := (H_sq_sub_T_K0_row11 p).2
    unfold C0
    rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_T_11,mul_zero,sub_zero] at hR
    rw [coeff_sub]
    exact hR
  have hW : HasCap 4 W := hasCap_eplus _ _ _
  have hL : HasCap 4 (eplusPoly (l 0) (l 1) (l 2)) := hasCap_eplus _ _ _
  have hψL : HasCap 8 (eplusPoly a s x*eplusPoly (l 0) (l 1) (l 2)) := hasCap_mul (hasCap_eplus _ _ _) hL
  have hq' := mem_V_sub_props p hq
  have hE : HasCap 12 E := hasCap_add (hasCap_add (hasCap_add (hasCap_add
      (hasCap_C_mul _ hC0) (hasCap_mul (hasCap_H p) hW)) (hasCap_mono (by decide) hψL))
      (hasCap_mono (by decide) (hasCap_polyOf3 v))) hq'.1
  have hE11 : E.coeff 11=ρ*p.D0_drop := by
    unfold E
    rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,hC011,H_eplus_row11,
      hψL 11 (by decide),hasCap_polyOf3 v 11 (by decide),hq'.2.1]
    ring
  have hR : P-T_drop p*H_drop p=T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)+E := by rw [hSplit]; ring
  obtain ⟨h16,h14,h13⟩ := T_eplus_high p (lp 0) (lp 1) (lp 2)
  have hLP : genSeamHighLprime p P=lp := by
    unfold genSeamHighLprime
    rw [hR]
    simp only [coeff_add,h16,h14,h13,hE 16 (by decide),hE 14 (by decide),hE 13 (by decide),add_zero]
    ext i; fin_cases i <;> simp
  refine ⟨hLP,?_⟩
  unfold genSeamRhoRead
  rw [hLP,hR]
  change ((T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)+E-T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)).coeff 11/p.D0_drop)=ρ
  have he : T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)+E-T_drop p*eplusPoly (lp 0) (lp 1) (lp 2)=E := by abel
  rw [he,hE11]
  exact mul_div_cancel_right₀ _ hD

#print axioms genSeamHigh_general
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart9
