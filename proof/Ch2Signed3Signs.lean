module

public import Ch2Signed3SignsRootsA
public import Ch2Signed3SignsRootsB

@[expose] public section
open Polynomial Matrix Filter Topology MultiplicationBudget.AResultant MultiplicationBudget.AQuadric
namespace MultiplicationBudget.Ch2Signed3
noncomputable section
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable (K : Type*) [Field K] [CharZero K]

def lo : Fin 6→ℝ := ![(3/4),2,(65/14),(84/13),(68/7),(67/4)]
def hi : Fin 6→ℝ := ![(4/5),(39/19),(14/3),(13/2),(39/4),(84/5)]
def tlo : Fin 6→ℝ := ![(1881520/2431249),(6625468/3252157),(2335016/502077),(38708163/5983426),(16397896/1684785),(27987319/1670111)]
def thi : Fin 6→ℝ := ![(336609/434957),(6698693/3288100),(10661685/2292484),(39217492/6062157),(12268593/1260524),(26836815/1601456)]
def sgU : Fin 6→ℤ := ![-1,-1,1,-1,-1,1]
def sgD : Fin 6→ℤ := ![1,-1,-1,-1,-1,-1]
theorem tight_exists (i:Fin 6) : ∃ x:ℝ,tlo i≤x ∧ x≤thi i ∧ (H ℝ).eval x=0 := by
  fin_cases i <;> simp only [tlo,thi]
  · exact exists0
  · exact exists1
  · exact exists2
  · exact exists3
  · exact exists4
  · exact exists5

theorem broad_unique (i:Fin 6) (x y:ℝ) (hx:lo i≤x ∧ x≤hi i) (hy:lo i≤y ∧ y≤hi i) (hx0:(H ℝ).eval x=0) (hy0:(H ℝ).eval y=0) : x=y := by
  fin_cases i <;> simp only [lo,hi] at hx hy
  · exact unique0 x y hx.1 hx.2 hy.1 hy.2 hx0 hy0
  · exact unique1 x y hx.1 hx.2 hy.1 hy.2 hx0 hy0
  · exact unique2 x y hx.1 hx.2 hy.1 hy.2 hx0 hy0
  · exact unique3 x y hx.1 hx.2 hy.1 hy.2 hx0 hy0
  · exact unique4 x y hx.1 hx.2 hy.1 hy.2 hx0 hy0
  · exact unique5 x y hx.1 hx.2 hy.1 hy.2 hx0 hy0

theorem cover (x:ℝ) (hx:(H ℝ).eval x=0) : ∃ i:Fin 6,lo i≤x ∧ x≤hi i := by
  rcases le_or_gt x (-(128:ℝ)) with h0|h0
  · linarith [tailLeft x h0]
  rcases le_or_gt x ((-509/8):ℝ) with h1|h1
  · linarith [gap0 x h0.le h1]
  rcases le_or_gt x ((-503/16):ℝ) with h2|h2
  · linarith [gap1 x h1.le h2]
  rcases le_or_gt x ((3/4):ℝ) with h3|h3
  · linarith [gap2 x h2.le h3]
  rcases le_or_gt x ((4/5):ℝ) with h4|h4
  · exact ⟨0,by simpa [lo] using h3.le,by simpa [hi] using h4⟩
  rcases le_or_gt x (2:ℝ) with h5|h5
  · linarith [gap3 x h4.le h5]
  rcases le_or_gt x ((39/19):ℝ) with h6|h6
  · exact ⟨1,by simpa [lo] using h5.le,by simpa [hi] using h6⟩
  rcases le_or_gt x ((65/14):ℝ) with h7|h7
  · linarith [gap4 x h6.le h7]
  rcases le_or_gt x ((14/3):ℝ) with h8|h8
  · exact ⟨2,by simpa [lo] using h7.le,by simpa [hi] using h8⟩
  rcases le_or_gt x ((84/13):ℝ) with h9|h9
  · linarith [gap5 x h8.le h9]
  rcases le_or_gt x ((13/2):ℝ) with h10|h10
  · exact ⟨3,by simpa [lo] using h9.le,by simpa [hi] using h10⟩
  rcases le_or_gt x ((68/7):ℝ) with h11|h11
  · linarith [gap6 x h10.le h11]
  rcases le_or_gt x ((39/4):ℝ) with h12|h12
  · exact ⟨4,by simpa [lo] using h11.le,by simpa [hi] using h12⟩
  rcases le_or_gt x ((67/4):ℝ) with h13|h13
  · linarith [gap7 x h12.le h13]
  rcases le_or_gt x ((84/5):ℝ) with h14|h14
  · exact ⟨5,by simpa [lo] using h13.le,by simpa [hi] using h14⟩
  rcases le_or_gt x (128:ℝ) with h15|h15
  · linarith [gap8 x h14.le h15]
  linarith [tailRight x h15.le]
def root (i:Fin 6) : ℝ := (tight_exists i).choose
theorem root_spec (i:Fin 6) : tlo i≤root i ∧ root i≤thi i ∧ (H ℝ).eval (root i)=0 := (tight_exists i).choose_spec
theorem root_broad (i:Fin 6) : lo i≤root i ∧ root i≤hi i := by
  have h:=root_spec i
  fin_cases i <;> norm_num [lo,hi,tlo,thi] at h ⊢ <;> constructor <;> linarith
def rootEquiv : Fin 6 ≃ {x:ℝ // (H ℝ).eval x=0} := Equiv.ofBijective (fun i=>⟨root i,(root_spec i).2.2⟩) (by
  constructor
  · intro i j he
    have eq : root i = root j := congrArg Subtype.val he
    have hsep : ∀ a b : Fin 6, a < b → hi a < lo b := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [lo, hi] at hab ⊢ <;> norm_num at hab ⊢
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso; linarith [(root_broad i).2, (root_broad j).1, hsep i j hlt, eq]
    · rfl
    · exfalso; linarith [(root_broad j).2, (root_broad i).1, hsep j i hgt, eq]
  · intro x
    obtain ⟨i,hi⟩:=cover x.val x.property
    exact ⟨i,Subtype.ext (broad_unique i _ _ (root_broad i) hi (root_spec i).2.2 x.property)⟩)
theorem signU (i:Fin 6) : 0 < ((sgU i):ℝ)*(U ℝ).eval (root i) := by
  have h:=root_spec i
  fin_cases i <;> norm_num [sgU,tlo,thi] at h ⊢
  · simpa using uSign0 _ (by linarith) (by linarith)
  · simpa using uSign1 _ (by linarith) (by linarith)
  · simpa using uSign2 _ (by linarith) (by linarith)
  · simpa using uSign3 _ (by linarith) (by linarith)
  · simpa using uSign4 _ (by linarith) (by linarith)
  · simpa using uSign5 _ (by linarith) (by linarith)

theorem signD (i:Fin 6) : 0 < ((sgD i):ℝ)*(D ℝ).eval (root i) := by
  have h:=root_spec i
  fin_cases i <;> norm_num [sgD,tlo,thi] at h ⊢
  · simpa using dSign0 _ (by linarith) (by linarith)
  · simpa using dSign1 _ (by linarith) (by linarith)
  · simpa using dSign2 _ (by linarith) (by linarith)
  · simpa using dSign3 _ (by linarith) (by linarith)
  · simpa using dSign4 _ (by linarith) (by linarith)
  · simpa using dSign5 _ (by linarith) (by linarith)

end
end MultiplicationBudget.Ch2Signed3
