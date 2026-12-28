import Ch10Closure.F8ListRemainder
namespace Ch10Closure.PromotionFullRank
open Polynomial Ch10Closure.IsolatedGapModel
noncomputable section
 def f8g (k:Nat) (a:F8Ring) : F8Ring := 1+((k-1:Nat):F8Ring)*dVal k a 1+(k:F8Ring)
 def f8HList (k:Nat) (ik a:F8Ring) : List F8Ring := [0,0,0,wVal k ik a 1 (f8g k a),0,1,uVal k a 1,0,1]
 def f8LList (k:Nat) (a:F8Ring) : List F8Ring := [0,-1,dVal k a 1,0,1]
 def f8TList (k:Nat) (ik a:F8Ring) := listMul (f8HList k ik a) (f8LList k a)
 def f8DList (k:Nat) (ik a:F8Ring) := listAdd (listAdd (f8TList k ik a) (f8HList k ik a)) [1,1,2,0,1]
 def f8QList (k:Nat) (a:F8Ring) :=
   let n:=12*k-4
   listAdd (listAdd (listAdd (listAdd (listMonom n 1) (listMonom (n-2) 1)) (listMonom (n-3) 1)) (listMonom (n-5) (f8g k a))) [0,1,1,0,0,0,0,0,1,0,0,1]
 def f8RawCols (k:Nat) (ik a:F8Ring) : List (List F8Ring) :=
   let H:=f8HList k ik a; let T:=f8TList k ik a;let Q:=f8QList k a
   [[1],[0,1],[0,0,1],[0,0,0,0,1],H,listMul T H] ++ (if k==4 then [listMul T T] else []) ++
     [Q,listMul Q [0,1],listMul Q [0,0,1],listMul Q [0,0,0,0,1],listMul Q H]
 theorem f8Comp_eq (k:Nat) (ik a:F8Ring) :
    f8MatrixComp k ik a=(f8RawCols k ik a).map (fun c=>listRemMod1009 c (f8DList k ik a)) := rfl
 def actualF8H (k:Nat) (ik a:F8Ring) := HPoly k ik a 1 (f8g k a)
 def actualF8L (k:Nat) (a:F8Ring) := LPoly k a 1
 def actualF8T (k:Nat) (ik a:F8Ring) := TPoly k ik a 1 (f8g k a)
 def actualF8D (k:Nat) (ik a:F8Ring) := DPoly k ik a 1 (f8g k a) ![1,1,2,1,1]
 def actualF8Q (k:Nat) (a:F8Ring) : Polynomial F8Ring :=
   let n:=12*k-4
   X^n+X^(n-2)+X^(n-3)+C (f8g k a)*X^(n-5)+X^11+X^8+X^2+X
 def actualF8Cols (k:Nat) (ik a:F8Ring) : List (Polynomial F8Ring) :=
   let H:=actualF8H k ik a;let T:=actualF8T k ik a;let Q:=actualF8Q k a
   [1,X,X^2,X^4,H,T*H] ++ (if k==4 then [T*T] else []) ++ [Q,Q*X,Q*X^2,Q*X^4,Q*H]
 theorem f8H_actual (k:Nat) (ik a:F8Ring) : toPoly (f8HList k ik a)=actualF8H k ik a := by
   simp [f8HList,actualF8H,HPoly,toPoly]; ring
 theorem f8L_actual (k:Nat) (a:F8Ring) : toPoly (f8LList k a)=actualF8L k a := by
   simp [f8LList,actualF8L,LPoly,toPoly]; ring
 theorem f8T_actual (k:Nat) (ik a:F8Ring) : toPoly (f8TList k ik a)=actualF8T k ik a := by
   rw [f8TList,toPoly_listMul,f8H_actual,f8L_actual];rfl
 theorem f8D_actual (k:Nat) (ik a:F8Ring) : toPoly (f8DList k ik a)=actualF8D k ik a := by
   rw [f8DList,toPoly_listAdd,toPoly_listAdd,f8T_actual,f8H_actual]
   simp [actualF8D,DPoly,actualF8H,actualF8T,toPoly]; ring
 theorem f8Q_actual (k:Nat) (a:F8Ring) : toPoly (f8QList k a)=actualF8Q k a := by
   simp [f8QList,actualF8Q,toPoly_listAdd,toPoly_listMonom,toPoly]; ring
 theorem f8Cols_actual (k:Nat) (ik a:F8Ring) : (f8RawCols k ik a).map toPoly=actualF8Cols k ik a := by
   unfold f8RawCols actualF8Cols
   simp only [List.map_append,List.map_cons,List.map_nil,toPoly_listMul,f8H_actual,f8T_actual,f8Q_actual]
   by_cases hk:k=4 <;> simp [hk,toPoly,toPoly_listMul,f8T_actual]
   all_goals repeat' apply And.intro
   all_goals ring
 theorem f8RemEmpty (d:List F8Ring) : listRemMod1009 [] d=[] := by
   simp [listRemMod1009,listRemStep,listTrim]

 def actualF8Matrix (N k:Nat) (ik a:F8Ring) : Matrix (Fin N) (Fin N) F8Ring :=
   Matrix.of fun i j=>(((actualF8Cols k ik a).getD j.val 0) %ₘ actualF8D k ik a).coeff i.val
 theorem f8_matrix_aligned (N k:Nat) (ik a:F8Ring)
    (hlen:(f8DList k ik a).length=13) (hmon:listCoeff (f8DList k ik a) 12=1)
    (hR:∀ j:Fin N,(listRemMod1009 ((f8RawCols k ik a).getD j.val []) (f8DList k ik a)).length≤12) :
    (Matrix.of fun (i j:Fin N)=>listCoeff ((f8MatrixComp k ik a).getD j.val []) i.val)=actualF8Matrix N k ik a := by
  ext i j
  change listCoeff ((f8MatrixComp k ik a).getD j.val []) i.val = _
  rw [f8Comp_eq]
  have hg := List.getD_map (l:=f8RawCols k ik a) (d:=[]) (n:=j.val)
    (fun c=>listRemMod1009 c (f8DList k ik a))
  rw [f8RemEmpty] at hg
  rw [hg,←toPoly_listCoeff]
  obtain ⟨hd,hdeg⟩:=monic_deg12_of_list _ hlen hmon
  have hrdeg : (toPoly (listRemMod1009 ((f8RawCols k ik a).getD j.val []) (f8DList k ik a))).degree < (toPoly (f8DList k ik a)).degree := by
    rw [hdeg]
    exact toPoly_deg_lt_of_len_le _ 12 (hR j)
  rw [listRemMod1009_correct _ _ hd hrdeg,f8D_actual]
  have hp := List.getD_map (l:=f8RawCols k ik a) (d:=[]) (n:=j.val) toPoly
  rw [f8Cols_actual] at hp
  have hp' : toPoly ((f8RawCols k ik a).getD j.val [])=(actualF8Cols k ik a).getD j.val 0 := by
    simpa only [toPoly] using hp.symm
  rw [hp']; rfl
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
 theorem f8_actual3_a1 : (actualF8Matrix 11 3 673 1).det=532 := by
  have hh : f8Matrix3 1=actualF8Matrix 11 3 673 1 :=
    f8_matrix_aligned 11 3 673 1 (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
  rw [←hh];exact f8_det_k3_a1
#print axioms f8_actual3_a1
 theorem f8_actual3_a2 : (actualF8Matrix 11 3 673 2).det=20 := by
  have hh : f8Matrix3 2=actualF8Matrix 11 3 673 2 :=
    f8_matrix_aligned 11 3 673 2 (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
  rw [←hh];exact f8_det_k3_a2
#print axioms f8_actual3_a2
 theorem f8_actual4_a1 : (actualF8Matrix 12 4 757 1).det=267 := by
  have hh : f8Matrix4 1=actualF8Matrix 12 4 757 1 :=
    f8_matrix_aligned 12 4 757 1 (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
  rw [←hh];exact f8_det_k4_a1
#print axioms f8_actual4_a1
 theorem f8_actual4_a2 : (actualF8Matrix 12 4 757 2).det=654 := by
  have hh : f8Matrix4 2=actualF8Matrix 12 4 757 2 :=
    f8_matrix_aligned 12 4 757 2 (by decide +kernel) (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)
  rw [←hh];exact f8_det_k4_a2
#print axioms f8_actual4_a2
end
end Ch10Closure.PromotionFullRank
