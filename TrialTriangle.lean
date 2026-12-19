module

public import TrialPlane

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Trials
variable {q : ℕ} {T : Design m q} {V U C : Dict (Ambient n) m}
namespace Triangle
def T₁ : Design 3 1 where
  a := 1/1000
  b := 997/1000
  apos := by norm_num
  bpos := by norm_num
  total := by norm_num
  L := fun _ => 0
  R := fun _ => 1
  ne := fun _ => by decide

theorem t_exact_unit : (((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2+(((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2=1 := by norm_num
def t : D := planar (((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) (((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) t_exact_unit
theorem tprime_exact_unit : (((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2+(-((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2=1 := by norm_num
def t' : D := planar (((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) (-((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) tprime_exact_unit
theorem s_exact_unit : (-((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2+(((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ))^2=1 := by norm_num
def s : D := planar (-((3 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) (((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ)) s_exact_unit
def A : Dict (Ambient 2) 3 := ![t,t',xray]
def B : Dict (Ambient 2) 3 := ![t,s,xray]
def cmp : Dict (Ambient 2) 3 := ![xray,s,yray]

variable {W : Dict (Ambient 2) 3}

theorem same : (∀ i j, |⟪(A i:Ambient 2),(A j:Ambient 2)⟫| = |⟪(B i:Ambient 2),(B j:Ambient 2)⟫|) ∧
    (∀ i j, i ≠ j → |⟪(A i:Ambient 2),(A j:Ambient 2)⟫| ≤ 3/5) ∧
    |⟪(A 0:Ambient 2),(A 2:Ambient 2)⟫| = 3/5 := by
  rw [show A 2 = xray by rfl]
  norm_num [Fin.forall_fin_succ,A,B,t,t',s,xray,dot]

theorem exact_A (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law T₁ A) W) :
    (∃ τ : Equiv.Perm (Fin 3), ∀ i, W (τ i) = A i) ∧ LiveMerge lam (law T₁ A) A W 0 (1/10) := by
  have e (i : Fin 1) : joint T₁ A i = (6/5:ℝ) • (xray:Ambient 2) := by
    ext j
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num [joint,T₁,A,xray,t,t']
  have hh : Function.Injective A := gram_injective (show (3:ℝ)/5 < 1 by norm_num)
    (fun i j hij => (le_abs_self _).trans (same.2.1 i j hij))
  obtain ⟨τ,hτ⟩ := exact T₁ A W hl (by linarith) hh
    (fun i _ => ⟨2,by rw [e,ray (by norm_num : (0:ℝ) < 6/5)]; rfl⟩) hu
  refine ⟨⟨τ,hτ⟩,τ 2,exact_occupation hl (by linarith) τ hτ 2,0,1,by decide,?_⟩
  rw [hτ,show A 2 = xray by rfl]
  apply merge_of_exact (a:=5/6) (b:=5/6) le_rfl (by norm_num) (by norm_num)
  · ext j
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num [A,xray,t,t']
  all_goals norm_num [A,xray,t,t',dot]

theorem comparator (hl : 0 < lam) (hl' : lam ≤ 1/2) :
    (∑ i, loss lam (B i:Ambient 2) cmp) ≤ 17*lam/5 := by
  have h : loss lam (t:Ambient 2) cmp ≤ lam * (7/5) := by
    apply fits (z:=![(3:ℝ)/5,0,4/5]) hl
    · intro i
      fin_cases i <;> norm_num
    · ext j
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
        norm_num [fit,cmp,xray,yray,t,Fin.sum_univ_succ]
    norm_num [mass,Fin.sum_univ_succ]
  have h₁ := stores (C:=cmp) (w:=s) hl (by linarith) 1 rfl
  have h₂ := stores (C:=cmp) (w:=xray) hl (by linarith) 0 rfl
  simp [B,Fin.sum_univ_succ]
  linarith

theorem obstruct_B (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law T₁ B) W) :
    (∃ j, Live lam (law T₁ B) W j ∧ ‖(W j:Ambient 2)-(yray:Ambient 2)‖ < 1/10) ∧
    ¬ Recovers B W (1/10) ∧ LiveMerge lam (law T₁ B) B W 0 (1/10) := by
  have e (i : Fin 1) : joint T₁ B i = (8/5:ℝ) • (yray:Ambient 2) := by
    ext j
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num [joint,T₁,B,yray,t,s]
  have hc (i : Fin 1) : ∃ j, (cmp j:Ambient 2) = direction (joint T₁ B i) :=
    ⟨2,by rw [e,ray (by norm_num : (0:ℝ)<8/5)]; rfl⟩
  obtain ⟨j,hj,h⟩ := force (d:=199/200) hl hu (comparator hl hl') hc 0 (e 0)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by norm_num [T₁]; nlinarith [mul_le_mul_of_nonneg_left hl' hl.le])
  have hn := proximity (ε:=1/10) h (by norm_num) (by norm_num)
  have hm (i) : ⟪(W j:Ambient 2),(B i:Ambient 2)⟫ < 1-1/10 := by
    apply misses hn
    revert i
    norm_num [B,yray,xray,t,s,dot,Fin.forall_fin_succ]
  refine ⟨⟨j,hj,hn⟩,excludes j hm,j,hj,0,1,by decide,?_⟩
  have hx := abs_lt.mp (coordinates hn 0)
  have hy := abs_lt.mp (coordinates hn 1)
  simp [yray] at hx hy
  apply merge_of_exact
    (a:=((W j:Ambient 2) 1 * (5/4)+(W j:Ambient 2) 0 * (5/3))/2)
    (b:=((W j:Ambient 2) 1 * (5/4)-(W j:Ambient 2) 0 * (5/3))/2)
    le_rfl (by linarith) (by linarith) _ (hm 0).le (hm 1).le
  ext i
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [B,t,s] <;> ring

#print axioms exact_A
#print axioms obstruct_B

end Triangle
end Trials
end Dictionary
