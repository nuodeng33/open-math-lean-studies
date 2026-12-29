module

public import LogRank.ColumnCostBalance

/-! Only the rank of a column's actual responses is charged. Null directions of the common features may depend on the factorization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {W : Y → Matrix X Z ℝ} {f : X → Y → Bool} {z : Matrix X Z ℝ} {G : X → Finset Y}

omit [Fintype Y] in
theorem replace (z B : Matrix X Z ℝ) :
    ∃ A : Matrix Z Z ℝ, mass A ≤ (B*zᵀ).rank ∧
      ∀ x : X, ∃ w : Z → ℝ, w ⬝ᵥ w ≤ B x ⬝ᵥ B x ∧
        (∀ i, w ⬝ᵥ z i = (B*zᵀ) x i) ∧ ∀ v, w ⬝ᵥ v = w ⬝ᵥ A *ᵥ v := by
  obtain ⟨D,hs,he⟩ := Angle.projection zᵀ
  let P := zᵀ*D
  have hp : P*P = P := by unfold P; rw [← Matrix.mul_assoc,he]
  let C := B * P
  have hc : C*zᵀ = B*zᵀ := by unfold C P; rw [Matrix.mul_assoc,he]
  have hr : C.rank ≤ (B*zᵀ).rank := by
    unfold C P
    rw [← Matrix.mul_assoc]
    exact rank_mul_le_left _ _
  obtain ⟨L,ht,hf⟩ := Angle.projection Cᵀ
  let A := Cᵀ*L
  have ha : A*A = A := by unfold A; rw [← Matrix.mul_assoc,hf]
  refine ⟨A,?_,fun x => ⟨C x,?_,?_,?_⟩⟩
  · have hm : mass A = (A.rank:ℝ) := by
      rw [mass,show Aᵀ = A from ht,ha,OrthogonalBound.trace _ ha]
    rw [hm]
    exact Nat.cast_le.mpr ((rank_mul_le_left Cᵀ L).trans ((rank_transpose C).le.trans hr))
  · have h : C x = P *ᵥ B x := by
      rw [show P *ᵥ B x = B x ᵥ* P from by rw [← mulVec_transpose,show Pᵀ = P from hs]]
      rfl
    rw [h]
    exact Jet.proj_contractive hs hp _
  · intro i
    exact congrArg (fun M => M x i) hc
  · intro v
    have hh : A *ᵥ C x = C x := by
      change (A*Cᵀ).col x = Cᵀ.col x
      rw [show A*Cᵀ = Cᵀ from hf]
    rw [dotProduct_mulVec,← mulVec_transpose,show Aᵀ = A from ht,hh]

def Certifies (f : X → Y → Bool) (z : Matrix X Z ℝ) (W : Y → Matrix X Z ℝ)
    (G : X → Finset Y) (k : ℕ) :=
  ∀ x y, y ∈ G x → W y x ⬝ᵥ W y x ≤ k ∧ 1 ≤ (W y*zᵀ) x x ∧
    ∀ i, f i y ≠ f x y → (W y*zᵀ) x i = 0

omit [Fintype Y] in
theorem book (hl : Certifies f z W G k) :
    ∃ A : Y → Matrix Z Z ℝ, Signal f z A G k ∧ ∀ y, mass (A y) ≤ (W y*zᵀ).rank := by
  choose A hA using fun y => replace z (W y)
  refine ⟨A,?_,fun y => (hA y).1⟩
  intro x y hy
  obtain ⟨w,hw,he,ht⟩ := (hA y).2 x
  obtain ⟨hb,hp,hh⟩ := hl x y hy
  exact ⟨w,w,hw.trans hb,hw.trans hb,hp.trans_eq (he x).symm,
    fun i h => (he i).trans (hh i h),ht⟩

end LogRank.ColumnCost
