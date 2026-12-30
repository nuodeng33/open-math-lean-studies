module

public import LogRank.VineyardCloud
public import LogRank.VineyardThin

/-! Compress representations specified only on the selected rows. Both the auxiliary labels and the side matrix may be specified afterwards. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {K : Type} [Fintype K]

def restrict (S : Finset X) (M : Matrix X Y ℝ) : Matrix X Y ℝ :=
  Matrix.of fun x y => if x ∈ S then M x y else 0

omit [Fintype X] in
theorem restrict_eval (S : Finset X) (M : Matrix X Y ℝ) (a : Y → ℝ) (x : X) :
    (restrict S M *ᵥ a) x = if x ∈ S then (M *ᵥ a) x else 0 := by
  by_cases hs : x ∈ S <;> simp [restrict,mulVec,dotProduct,hs]

theorem restrict_rank (S : Finset X) (M : Matrix X Y ℝ) :
    (restrict S M).rank ≤ M.rank := by
  let Q : Matrix X X ℝ := diagonal (fun i => if i ∈ S then 1 else 0)
  have he : restrict S M = Q*M := by
    ext x y
    by_cases hs : x ∈ S <;> simp [Q,diagonal_mul,restrict,hs]
  rw [he]
  exact rank_mul_le_right _ _

theorem Cloud.refit (h : Cloud z D r θ) (S : Finset X)
    {B : Fin D → X → J → ℝ} (hb : ∀ n x, en (B n x) ≤ 1)
    (A : Matrix X K ℝ) (M : Matrix X Y ℝ) (hm : (M.rank:ℝ) ≤ r) :
    ∃ L : Matrix X (Joint I J D) ℝ, L.rank ≤ M.rank ∧
      LinearMap.range L.mulVecLin ≤ LinearMap.range (restrict S M).mulVecLin ⊔
        LinearMap.range (restrict S A).mulVecLin ∧
      Angle.mass L ≤ 2 * (Fintype.card X:ℝ) ∧
      ∀ (v : Y → ℝ) (a : K → ℝ) (b : Joint I J D → ℝ),
        (∀ x ∈ S, (A *ᵥ a) x + (tensor D θ z B *ᵥ b) x = (M *ᵥ v) x) →
        ∃ (c : K → ℝ) (d : Joint I J D → ℝ),
          (∀ x ∈ S, (A *ᵥ c) x + (L *ᵥ d) x = (M *ᵥ v) x) ∧ en c + en d ≤ en a + en b := by
  let B' : Fin D → X → J → ℝ := fun n x => if x ∈ S then B n x else 0
  have hb' (n x) : en (B' n x) ≤ 1 := by
    by_cases hx : x ∈ S
    · simpa [B',hx] using hb n x
    simp [B',hx,en]
  have hw : tensor D θ z B' = restrict S (tensor D θ z B) := by
    ext x i
    by_cases hx : x ∈ S <;> simp [tensor,B',restrict,hx]
  obtain ⟨L,hl,hr,hc,he⟩ := thin h.pos h.theta h.small h.allows h.unit hb' h.cov h.angle
    (restrict S A) (restrict S M) ((Nat.cast_le.mpr (restrict_rank S M)).trans hm)
  refine ⟨L,hl.trans (restrict_rank S M),hr,hc,fun v a b hh => ?_⟩
  have ht : restrict S A *ᵥ a + tensor D θ z B' *ᵥ b = restrict S M *ᵥ v := by
    rw [hw]
    funext x
    rw [Pi.add_apply,restrict_eval,restrict_eval,restrict_eval]
    by_cases hx : x ∈ S
    · simpa [hx] using hh x hx
    simp [hx]
  obtain ⟨c,d,hf,hg⟩ := he _ ⟨v,rfl⟩ a b ht
  refine ⟨c,d,fun x hx => ?_,hg⟩
  simpa only [Pi.add_apply,mulVecLin_apply,restrict_eval,ite_eq_left hx] using congrFun hf x

end LogRank.Vineyard
