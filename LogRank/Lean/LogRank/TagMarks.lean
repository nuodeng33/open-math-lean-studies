module

public import LogRank.TagCoeff
public import LogRank.TagInterp
public import LogRank.TagMin

/-! Independent univariate corrections on finitely many extra coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z] [Fintype J]

structure Marks (J : Type) (p : Key Z d → ℝ) (k : ℕ) (θ : ℝ) where
  a : J → Z → ℝ
  full : ∀ u : Z → ℝ, trimEval (d := d) k u ∈
    Submodule.span ℝ (Set.range fun j => trimEval k (a j))
  w : J → Fin (k+1) → ℝ
  inj : ∀ j, Function.Injective (w j)
  f : J → Polynomial ℝ
  bound : ∀ j, (f j).natDegree ≤ k
  zero : ∀ j, (f j).eval 0 = 0
  hits : ∀ j i, Jet.eval (a j) ⬝ᵥ p + (f j).eval (w j i) ∈ ({0,θ} : Set ℝ)
  sep : J → Polynomial ℝ
  cap : ∀ j, (sep j).natDegree ≤ k+1
  off : ∀ j, (sep j).eval 0 = 0
  on : ∀ j i, (sep j).eval (w j i) = 1


theorem tag_all {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    ∃ (w : Fin (k+1) → ℝ) (p : Polynomial ℝ), Function.Injective w ∧
      (∀ i, w i ≠ 0) ∧ p.natDegree ≤ k ∧ p.eval 0 = 0 ∧
      ∀ i, c + p.eval (w i) ∈ ({0,θ} : Set ℝ) := by
  by_cases h : 2 ≤ k
  · exact tag_poly h hθ _
  obtain rfl : k = 1 := by omega
  by_cases he : c ∈ ({0,θ} : Set ℝ)
  · refine ⟨fun i => (i.val:ℝ)+1,0,?_,fun _ => by positivity,by simp,by simp,fun _ => ?_⟩
    · exact fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h))
    simpa only [Polynomial.eval_zero,add_zero] using he
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at he
  let w : Fin (1+1) → ℝ := fun i => if i.val = 0 then -c else θ-c
  refine ⟨w,Polynomial.X,?_,?_,by simp,by simp,?_⟩
  · intro i j heq
    by_contra hn
    unfold w at heq
    split_ifs at heq <;> first | omega | linarith only [heq,hθ]
  · intro i
    unfold w
    split
    · exact neg_ne_zero.mpr he.1
    exact sub_ne_zero.mpr (Ne.symm he.2)
  intro i
  rw [Polynomial.eval_X]
  unfold w
  split <;> simp

theorem markers (hk : 1 ≤ k) (hθ : 0 < θ) (p : Key Z d → ℝ) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (Marks J p k θ) := by
  obtain ⟨J,hJ,A,hA⟩ := enough_points Z k d
  choose w f hi hn hf h0 ht using fun j => tag_all hk hθ (Jet.eval (A j) ⬝ᵥ p)
  choose g hg hg₀ hh using fun j => tag_detector (hn j)
  exact ⟨J,hJ,⟨⟨A,hA,w,hi,f,hf,h0,ht,g,hg,hg₀,hh⟩⟩⟩

variable {p : Key Z d → ℝ} (M : Marks J p k θ)

def correction (M : Marks J p k θ) (t : ℝ) : Key (Z ⊕ J) d → ℝ :=
  ∑ j, mark d (.inr j) (M.f j) t

theorem corr_cont : Continuous (correction M) :=
  continuous_finsetSum _ fun j _ => mark_cont d (Sum.inr j : Z ⊕ J) (M.f j)

@[simp] theorem corr_zero : correction M 0 = 0 := by
  exact sum_eq_zero fun j _ => mark_zero (M.zero j) _ _

theorem corr_degree (t : ℝ) : DegreeLE (correction M t) k := by
  intro w hw
  rw [correction,Finset.sum_apply]
  exact sum_eq_zero fun j _ => mark_degree (M.bound j) d _ t w hw


omit [Fintype Z] [Fintype J] in
theorem mark_absent {R : Polynomial ℝ} (h0 : R.eval 0 = 0) (u : ℝ) (w : Key Z d) (i : Z)
    (hi : i ∉ w.val) : mark d i R u w = 0 := by
  rw [mark,Finset.sum_apply]
  apply sum_eq_zero
  intro a _
  rw [Pi.smul_apply]
  by_cases ha : a.val = 0
  · have he : R.coeff a.val = 0 := by rw [ha,Polynomial.coeff_zero_eq_eval_zero,h0]
    rw [he,zero_mul,zero_smul]
  rw [Pi.single_eq_of_ne ?_,smul_zero]
  intro h
  apply hi
  rw [h]
  exact List.mem_replicate.mpr ⟨ha,rfl⟩

theorem down_corr (t : ℝ) : down (correction M t) = 0 := by
  funext w
  change correction M t (tagKey J w) = 0
  rw [correction,Finset.sum_apply]
  exact sum_eq_zero fun j _ => mark_absent (M.zero j) _ _ _ (by simp [tagKey])

end LogRank.NilTest
