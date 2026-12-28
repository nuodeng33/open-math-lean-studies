module

public import LogRank.SquareSlotBlock

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix

variable {I A K L : Type} {s : ℕ}

/-- The overlap of the two matchings is a sum of squares of row pairings. -/
theorem squares [Fintype K] [Fintype L] (U : K → L → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, U a b * U c d * (U a d * U c b)) =
      ∑ a, ∑ c, (∑ b, U a b * U c b) ^ 2 := by
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sq, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  ring

theorem split_positive [Fintype I] [Fintype A] [DecidableEq A] {U : (A → I) → ℝ} (hU : Invariant U)
    (σ : Perm (A ⊕ A)) :
    0 ≤ ∑ x, splitProduct U x * splitProduct U (x ∘ σ) := by
  classical
  obtain ⟨K,L,hK,hL,e,f,p,q,h₁,h₂,h₃,h₄⟩ := route σ
  rw [← Equiv.sum_comp (pack (I := I) e f)
    (fun x => splitProduct U x * splitProduct U (x ∘ σ))]
  simp only [Fintype.sum_prod_type, pair_pack hU σ e f p q h₁ h₂ h₃ h₄]
  rw [squares (fun a b => U (blend e (a,b)))]
  exact sum_nonneg fun a _ => sum_nonneg fun c _ => sq_nonneg _

/-- Two copies occupying the two consecutive blocks. -/
def twice (U : (Fin s → I) → ℝ) (x : Fin (s+s) → I) : ℝ :=
  U (fun i => x (Fin.castAdd s i)) * U (fun j => x (Fin.natAdd s j))

theorem twice_split (U : (Fin s → I) → ℝ) (x : Fin (s+s) → I) :
    twice U x = splitProduct U (x ∘ (finSumFinEquiv (m := s) (n := s))) := by
  simp [twice, splitProduct, Function.comp_def]

variable [Fintype I]

theorem twice_perm_nonneg {U : (Fin s → I) → ℝ}
    (hU : ∀ (x : Fin s → I) (π : Perm (Fin s)), U (x ∘ π) = U x)
    (σ : Perm (Fin (s+s))) :
    0 ≤ twice U ⬝ᵥ (twice U ∘ (fun x => x ∘ σ)) := by
  let e : Fin s ⊕ Fin s ≃ Fin (s+s) := finSumFinEquiv
  refine (split_positive (U := U) hU (e.symm.permCongr σ)).trans_eq ?_
  symm
  rw [dotProduct]
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl I)) _ _ fun x => ?_
  rw [Function.comp_apply, twice_split, twice_split]
  have hh : (e.symm.arrowCongr (Equiv.refl I)) x = x ∘ e := rfl
  rw [hh]
  have heq : (x ∘ e) ∘ (e.symm.permCongr σ) = (x ∘ σ) ∘ e := by
    funext k
    simp only [Function.comp_apply, Equiv.permCongr_apply, symm_symm, apply_symm_apply]
  rw [heq]

theorem twice_norm (U : (Fin s → I) → ℝ) :
    twice U ⬝ᵥ twice U = (U ⬝ᵥ U) ^ 2 := by
  let e : Fin s ⊕ Fin s ≃ Fin (s+s) := finSumFinEquiv
  let b := (Equiv.sumArrowEquivProdArrow (Fin s) (Fin s) I).symm.trans
    (e.arrowCongr (Equiv.refl I))
  have hb (x y : Fin s → I) : twice U (b (x,y)) = U x * U y := by
    rw [twice_split]
    have h : b (x,y) ∘ e = Sum.elim x y := by
      funext i
      change Sum.elim x y (e.symm (e i)) = _
      rw [symm_apply_apply]
    change splitProduct U (b (x,y) ∘ e) = _
    rw [h]
    rfl
  rw [dotProduct, ← Equiv.sum_comp b (fun x => twice U x * twice U x),
    Fintype.sum_prod_type, sq, dotProduct, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [hb]
  ring

end LogRank.Square
