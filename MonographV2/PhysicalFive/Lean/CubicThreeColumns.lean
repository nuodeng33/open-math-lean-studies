import FiniteSecantColumns
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
abbrev Theta3:=ℝ×ℝ×ℝ
def step3 (p d:Theta3) (s:ℝ):Theta3:=(p.1+s*d.1,p.2.1+s*d.2.1,p.2.2+s*d.2.2)
def mark3 (p:Theta3) (v Y z:ℝ) (j:Fin 5):ℝ:=upperFive p.1 p.2.1 p.2.2 v Y z j

/-- Exact directional identity at arbitrary marked lower data. No derivatives
of the lower germ occur in these three columns: the lower rows do not depend
on the three free cubic parameters. -/
theorem mark3_affine (p d:Theta3) (s v Y z:ℝ) (j:Fin 5):
 mark3 (step3 p d s) v Y z j=mark3 p v Y z j+s*(mark3 d v Y z j-mark3 0 v Y z j):=by
 refine Fin.cases ?_ (fun i=>?_) j
 · dsimp only [mark3,upperFive,Fin.cases_zero,step3]
   unfold upperConstant
   dsimp only [Prod.fst_zero,Prod.snd_zero]
   ring
 · dsimp only [mark3,upperFive,Fin.cases_succ]
   fin_cases i <;> dsimp [step3,upperPositive] <;> ring

def f1Wt (i:ℕ):ℝ:=match i with
  |  0 => 29/12  |  1 => 869/258  |  2 => 953/516  |  3 => 407/258  |  4 =>  -499/258  | 5 =>  -2/3 | _ => 0
def g1Wt (i:ℕ):ℝ:=match i with
  |  0 =>  -769/86  |  1 => 2981/516  |  2 =>  -889/258  |  3 => 155/258  | 4 => 2/3 | _ => 0
def f2Wt (i:ℕ):ℝ:=match i with
  | 0 => 79602215/4260096 | 1 => 387211765/91592064 | 2 => 51748235/20353792 | 3 => 762497903/91592064 | 4 =>  -85952709/10176896 | _ => 0
def g2Wt (i:ℕ):ℝ:=match i with
  | 0 =>  -428696081/10176896 | 1 => 6596951591/183184128 | 2 =>  -2195570761/91592064 | 3 => 814281965/91592064 | _ => 0
def conv (f g:ℕ→ℝ) (i:ℕ):ℝ:=∑j∈Finset.range (i+1),f j*g (i-j)
/-- Original cubic background Vθ specialized to G○ with r=-5 and s=3. -/
def bg3 (p:Theta3) (i:Fin 9):ℝ :=
 p.1*(conv f1Wt g2Wt i+conv f2Wt g1Wt i)+2*p.2.1*conv f1Wt g1Wt i+
 (if i.val=0 then -5*p.2.2+3*(1+7*p.2.1/3) else 0)+
 (if i.val=1 then -5*(1-p.2.1/3) else 0)
theorem bg3_affine (p d:Theta3) (s:ℝ) (i:Fin 9):
 bg3 (step3 p d s) i=bg3 p i+s*(bg3 d i-bg3 0 i):=by
 unfold bg3 step3;dsimp only [Prod.fst_zero,Prod.snd_zero];split_ifs <;> ring

def secantEntry (H G v w m n:ℝ):ℝ:=H*(m-v*secantSlope v w m n)+G*secantSlope v w m n
theorem entry_combine (h g v w m m1 m0 n n1 n0 s:ℝ):
 secantEntry h g v w (m+s*(m1-m0)) (n+s*(n1-n0))=
 secantEntry h g v w m n+s*(secantEntry h g v w m1 n1-secantEntry h g v w m0 n0):=by
 unfold secantEntry secantSlope;ring
def pairEnergy3 (p:Theta3) (v w Y z U t:ℝ) (i:Fin 9):ℝ:=
 bg3 p i+∑ j,secantEntry (hCon i j) (gCon i j) v w (mark3 p v Y z j) (mark3 p w U t j)
theorem physical_cubic_three_columns (p d:Theta3) (v w Y z U t:ℝ) (i:Fin 9):
 HasDerivAt (fun s=>pairEnergy3 (step3 p d s) v w Y z U t i)
 (pairEnergy3 d v w Y z U t i-pairEnergy3 0 v w Y z U t i) 0 :=by
 let A:=pairEnergy3 p v w Y z U t i
 let B:=pairEnergy3 d v w Y z U t i-pairEnergy3 0 v w Y z U t i
 have e:(fun s=>pairEnergy3 (step3 p d s) v w Y z U t i)=fun s=>A+s*B:=by
  funext s
  dsimp only [A,B,pairEnergy3]
  rw [bg3_affine]
  simp_rw [mark3_affine,entry_combine]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib]
  ring
 rw [e];exact (by simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const B).const_add A)
#print axioms physical_cubic_three_columns
end
end StructureCompetition.Physical45.CompensationRoots
