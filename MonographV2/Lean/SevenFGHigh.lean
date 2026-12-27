import SevenTopPivots
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def convCoeff {n m:ℕ} (tau rho:ℝ) (x:Fin n→ℝ) (y:Fin m→ℝ) (k:ℕ):ℝ := ∑ i,∑ j,slotPairCoeff tau rho (x i) (y j) i.val j.val k

def zeroPad {n:ℕ} (x:Fin n→ℝ) (k:ℕ):ℝ := if h:k<n then x ⟨k,h⟩ else 0

def sevenFvec (tau rho kap p:ℝ) (M:Fin 13→ℝ) (N R K:Fin 9→ℝ) (O:Fin 13→ℝ):Fin 25→ℝ := fun k=>
    convCoeff tau rho M M k.val-convCoeff tau rho N N k.val+kap*(convCoeff tau rho R R k.val-convCoeff tau rho K K k.val)+p*(convCoeff tau rho M R k.val-convCoeff tau rho N K k.val)+zeroPad O k.val

def sevenGvec (tau rho:ℝ) (M:Fin 13→ℝ) (N R K:Fin 9→ℝ) (O:Fin 13→ℝ):Fin 21→ℝ := fun k=>
    convCoeff tau rho M R k.val-convCoeff tau rho N K k.val+zeroPad O k.val

theorem seven_FG_high (tau rho kap p h v w d e:ℝ) (M:Fin 13→ℝ) (N R K:Fin 9→ℝ) (O P:Fin 13→ℝ)
    (m12:M 12=1) (m11:M 11=0) (m10:M 10=h+d) (m9:M 9=v+e) (m7:M 7=w+h*e+v*d)
    (r8:R 8=1) (r7:R 7=0) (r6:R 6=h) (r5:R 5=v) (r3:R 3=w) (n7:N 7=0) (k7:K 7=0) :
    let F:=sevenFvec tau rho kap p M N R K O
    let G:=sevenGvec tau rho M N R K P
    F 24=1 ∧ F 23=0 ∧ F 22=2*(h+d) ∧ F 21=2*(v+e) ∧ F 19=2*(w+h*e+v*d)+2*(h+d)*(v+e) ∧
    G 20=1 ∧ G 19=0 ∧ G 18=2*h+d ∧ G 17=2*v+e ∧ G 15=(w+h*e+v*d)+w+(h+d)*v+(v+e)*h := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num [sevenFvec,sevenGvec,convCoeff,slotPairCoeff,zeroPad,Fin.sum_univ_succ,m12,m11,m10,m9,m7,r8,r7,r6,r5,r3,n7,k7] <;> ring
#print axioms seven_FG_high
end
end ChapterSixVolume
