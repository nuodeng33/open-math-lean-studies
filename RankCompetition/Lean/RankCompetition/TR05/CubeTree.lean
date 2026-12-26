module

public import RankCompetition.TR05.CubeSplit

/-!
An executable certificate for the layer decomposition. All tests
on its dimensions are Boolean comparisons of natural numbers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

theorem one (d : ℕ) : Fits d [] 1 := by
  refine ⟨0,?_⟩
  intro w hw
  have he : fixed d [] = ⊥ := by simp [fixed]
  rw [he,Submodule.mem_bot,Fin.sum_univ_one] at hw
  ext i : 1
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  obtain ⟨ha,hb⟩ := (cube d).tangent_kernel _ _ _ hw
  exact Prod.ext ha hb

inductive Cuts where
  | stop
  | unit
  | step (m : ℕ) (left right : Cuts)

def Cuts.valid : Cuts → ℕ → List ℕ → ℕ → Bool
  | .stop,_,_,r => r == 0
  | .unit,_,l,r => r == 1 && l.isEmpty
  | .step _ _ _,0,_,_ => false
  | .step m a b,d+1,l,r =>
    decide (m ≤ r) && decide ((cut false l).length + m*(d+1)+(r-m) ≤ 2^d) &&
    decide ((cut true l).length + (r-m)*(d+1)+m ≤ 2^d) &&
    a.valid d (cut false l) m && b.valid d (cut true l) (r-m)

theorem Cuts.fits (p : Cuts) {l : List ℕ} (h : p.valid d l k = true) : Fits d l k := by
  induction p generalizing d l k with
  | stop =>
    simp only [valid,beq_iff_eq] at h
    subst k
    exact Binary.none d l
  | unit =>
    simp [valid] at h
    obtain ⟨rfl,rfl⟩ := h
    exact one d
  | step m a b ha hb =>
    cases d with
    | zero => simp [valid] at h
    | succ d =>
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨he,hu⟩,hv⟩,ha'⟩,hb'⟩ := h
      exact divide_at he (ha ha') (hb hb') hu hv

def spares (d q : ℕ) : List ℕ :=
  [0,3,5,6] ++ (List.range d).map (fun i => 2^i) ++
    ((List.range (d-3)).map (fun i => (if i<2*q then 2 else 1) + 2^(i+3))) ++
    (List.range q).flatMap (fun j =>
      let c := 1 + 3*2^(3+2*j)
      c :: (List.range d).map fun t => c ^^^ 2^t)

end RankCompetition.TR05.Binary
