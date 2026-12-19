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

namespace Two
def T₂ : Design 2 1 where
  a := 1/100000
  b := 99998/100000
  apos := by norm_num
  bpos := by norm_num
  total := by norm_num
  L := fun _ => 0
  R := fun _ => 1
  ne := fun _ => by decide

theorem t_exact_unit : (((12 : ℕ) : ℝ)/((13 : ℕ) : ℝ))^2+(((5 : ℕ) : ℝ)/((13 : ℕ) : ℝ))^2=1 := by norm_num
def t : D := planar (((12 : ℕ) : ℝ)/((13 : ℕ) : ℝ)) (((5 : ℕ) : ℝ)/((13 : ℕ) : ℝ)) t_exact_unit
theorem tprime_coordinates_unit :
    (((12 : ℕ) : ℝ) / ((13 : ℕ) : ℝ)) ^ 2 +
    (-((5 : ℕ) : ℝ) / ((13 : ℕ) : ℝ)) ^ 2 = 1 := by norm_num

def t' : D := planar (((12 : ℕ) : ℝ) / ((13 : ℕ) : ℝ))
  (-((5 : ℕ) : ℝ) / ((13 : ℕ) : ℝ)) tprime_coordinates_unit
theorem s_exact_unit : (-((12 : ℕ) : ℝ)/((13 : ℕ) : ℝ))^2+(((5 : ℕ) : ℝ)/((13 : ℕ) : ℝ))^2=1 := by norm_num
def s : D := planar (-((12 : ℕ) : ℝ)/((13 : ℕ) : ℝ)) (((5 : ℕ) : ℝ)/((13 : ℕ) : ℝ)) s_exact_unit
def A : Dict (Ambient 2) 2 := ![t,t']
def B : Dict (Ambient 2) 2 := ![t,s]
def cmp : Dict (Ambient 2) 2 := ![xray,yray]
def penalty : ℝ := ((4 : ℕ) : ℝ)/((5 : ℕ) : ℝ)
theorem pos : 0 < penalty := by norm_num [penalty]
variable {W : Dict (Ambient 2) 2}

theorem same : (∀ i j, |⟪(A i:Ambient 2),(A j:Ambient 2)⟫| = |⟪(B i:Ambient 2),(B j:Ambient 2)⟫|) ∧
    ∀ i j, i ≠ j → |⟪(B i:Ambient 2),(B j:Ambient 2)⟫| = 119/169 := by
  norm_num [Fin.forall_fin_succ,A,B,t,t',s,dot]

theorem no_merge (hu : Optimal penalty (law T₂ B) W) :
    (∃ τ : Equiv.Perm (Fin 2), ∀ i, W (τ i) = B i) ∧
    ∀ ε δ : ℝ, 0 < δ → ¬ LiveMerge penalty (law T₂ B) B W ε δ := by
  have e (i : Fin 1) : joint T₂ B i = (10/13:ℝ) • (yray:Ambient 2) := by
    ext j
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num [joint,T₂,B,yray,t,s]
  have hh : Function.Injective B := gram_injective (show (119:ℝ)/169 < 1 by norm_num)
    (fun i j hij => (le_abs_self _).trans_eq (same.2 i j hij))
  obtain ⟨τ,hτ⟩ := exact T₂ B W pos (by norm_num [penalty]) hh
    (fun i h => by norm_num [e,norm_smul,penalty] at h) hu
  refine ⟨⟨τ,hτ⟩,?_⟩
  rintro ε δ hd ⟨j,_,i,k,hi,_,h₁,h₂⟩
  obtain ⟨l,rfl⟩ := τ.surjective j
  rw [hτ] at h₁ h₂
  rcases (show l=i ∨ l=k by omega) with rfl|rfl
  · rw [real_inner_self_eq_norm_sq,unit_norm] at h₁
    linarith
  rw [real_inner_self_eq_norm_sq,unit_norm] at h₂
  linarith

theorem forced_merge (hu : Optimal penalty (law T₂ A) W) :
    LiveMerge penalty (law T₂ A) A W 0 (1/20) ∧ ¬ Recovers A W (1/20) := by
  have e (i : Fin 1) : joint T₂ A i = (24/13:ℝ) • (xray:Ambient 2) := by
    ext j
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num [joint,T₂,A,xray,t,t']
  have hc (i : Fin 1) : ∃ j, (cmp j:Ambient 2) = direction (joint T₂ A i) :=
    ⟨0,by rw [e,ray (by norm_num : (0:ℝ)<24/13)]; rfl⟩
  have hs : ∑ i, loss penalty (A i:Ambient 2) cmp ≤ 1 := by
    rw [Fin.sum_univ_two]
    apply le_trans (add_le_add (loss_le_zero pos) (loss_le_zero pos))
    norm_num
  obtain ⟨j,hj,h⟩ := force (d:=4999/5000) pos hu hs hc 0 (e 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [penalty]) (by norm_num [penalty,T₂])
  have hn := proximity (ε:=1/50) h (by norm_num) (by norm_num)
  have hm (i) : ⟪(W j:Ambient 2),(A i:Ambient 2)⟫ < 1-1/20 := by
    apply misses hn
    revert i
    norm_num [A,xray,t,t',dot,Fin.forall_fin_succ]
  refine ⟨⟨j,hj,0,1,by decide,?_⟩,excludes j hm⟩
  have hx := abs_lt.mp (coordinates hn 0)
  have hy := abs_lt.mp (coordinates hn 1)
  simp [xray] at hx hy
  apply merge_of_exact
    (a:=((W j:Ambient 2) 0 * (13/12)+(W j:Ambient 2) 1 * (13/5))/2)
    (b:=((W j:Ambient 2) 0 * (13/12)-(W j:Ambient 2) 1 * (13/5))/2)
    le_rfl (by linarith) (by linarith) _ (hm 0).le (hm 1).le
  ext i
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [A,t,t'] <;> ring

#print axioms no_merge
#print axioms forced_merge
end Two
end Trials
end Dictionary
