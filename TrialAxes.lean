module

public import TrialPairs

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Trials
variable {q : ℕ} {T : Design m q} {V U C : Dict (Ambient n) m}

namespace Antipodes
def nx : D := planar (-1) 0 (by norm_num)
def ny : D := planar 0 (-1) (by norm_num)
def A : Dict (Ambient 2) 4 := ![xray,nx,yray,ny]
theorem w_exact_unit : (r/((2 : ℕ) : ℝ))^2+(r/((2 : ℕ) : ℝ))^2=1 := by nlinarith [r2]
def w : D := planar (r/((2 : ℕ) : ℝ)) (r/((2 : ℕ) : ℝ)) w_exact_unit
theorem nw_exact_unit : (-r/((2 : ℕ) : ℝ))^2+(-r/((2 : ℕ) : ℝ))^2=1 := by nlinarith [r2]
def nw : D := planar (-r/((2 : ℕ) : ℝ)) (-r/((2 : ℕ) : ℝ)) nw_exact_unit
def cmp : Dict (Ambient 2) 4 := ![xray,nx,w,nw]

theorem ortho : ∀ i j, i ≠ j → ⟪(A i:Ambient 2),(A j:Ambient 2)⟫ ≤ 0 := by
  norm_num [Fin.forall_fin_succ,A,xray,nx,yray,ny,dot]

variable {W : Dict (Ambient 2) 4}

theorem no_merge (hl : 0 < lam) (hl' : lam ≤ 1/2) (hu : Optimal lam (law innerPair A) W) :
    (∃ τ : Equiv.Perm (Fin 4), ∀ i, W (τ i) = A i) ∧
    ∀ ε δ : ℝ, ε < 1 → 0 < δ → ¬ LiveMerge lam (law innerPair A) A W ε δ := by
  have e : ∀ i, joint innerPair A i = 0 := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    constructor
    · change (xray:Ambient 2)+(nx:Ambient 2)=0
      ext j
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> norm_num [xray,nx]
    change (yray:Ambient 2)+(ny:Ambient 2)=0
    ext j <;> rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
      norm_num [yray,ny]
  obtain ⟨τ,hτ⟩ := exact innerPair A W hl (by linarith) (gram_injective zero_lt_one ortho)
    (fun i h => by rw [e,norm_zero] at h; exact (h.not_ge hl.le).elim) hu
  refine ⟨⟨τ,hτ⟩,?_⟩
  rintro ε δ he hd ⟨j,_,i,k,hi,⟨a,b,ha,hb,h⟩,h₁,h₂⟩
  obtain ⟨l,rfl⟩ := τ.surjective j
  rw [hτ] at h h₁ h₂
  have li : l ≠ i := fun hi => by rw [hi,real_inner_self_eq_norm_sq,unit_norm] at h₁; linarith
  have lk : l ≠ k := fun hk => by rw [hk,real_inner_self_eq_norm_sq,unit_norm] at h₂; linarith
  rw [dist_eq_norm] at h
  have hi' := cs (A l:Ambient 2) ((A l:Ambient 2) - (a • (A i:Ambient 2) + b • (A k:Ambient 2)))
  rw [inner_sub_right,real_inner_self_eq_norm_sq,unit_norm,inner_add_right,real_inner_smul_right,
    real_inner_smul_right] at hi'
  linarith [mul_nonpos_of_nonneg_of_nonpos (hd.le.trans ha) (ortho l i li),
    mul_nonpos_of_nonneg_of_nonpos (hd.le.trans hb) (ortho l k lk)]

theorem comparator (hl : 0 < lam) (hl' : lam ≤ 1/2) :
    (∑ i, loss lam (A i:Ambient 2) cmp) ≤ 7*lam := by
  have h₁ := stores (C:=cmp) (w:=xray) hl (by linarith) 0 rfl
  have h₂ := stores (C:=cmp) (w:=nx) hl (by linarith) 1 rfl
  have h₃ : loss lam (yray:Ambient 2) cmp ≤ lam * (5/2) := by
    apply fits (z:=![(0:ℝ),1,r,0]) hl
    · intro i
      fin_cases i <;> norm_num <;> exact rp.le
    · ext j
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
        norm_num [fit,cmp,nx,w,yray,Fin.sum_univ_succ] <;> nlinarith [r2]
    simp [mass,Fin.sum_univ_succ]
    linarith [rhi]
  have h₄ : loss lam (ny:Ambient 2) cmp ≤ lam * (5/2) := by
    apply fits (z:=![(1:ℝ),0,0,r]) hl
    · intro i
      fin_cases i <;> norm_num <;> exact rp.le
    · ext j
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
        norm_num [fit,cmp,xray,nw,ny,Fin.sum_univ_succ] <;> nlinarith [r2]
    simp [mass,Fin.sum_univ_succ]
    linarith [rhi]
  simp [A,Fin.sum_univ_succ]
  linarith

end Antipodes
end Trials
end Dictionary
