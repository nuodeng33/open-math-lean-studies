module

public import LogRank.WillowLeading
public import LogRank.RowCodesReduced
public import LogRank.Messages

/-! Independent universes for both inputs and the factorization space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Real Matrix LogRankConjecture

universe u v w
variable {A c : ℝ} {X : Type u} {Y : Type v}

/-- The local hypothesis tested on finite injective labelings. -/
def Supported (f : X → Y → Bool) (A : ℝ) : Prop :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (l : I ↪ X) (p : J ↪ Y),
    Affordable (fun i j => f (l i) (p j)) A

theorem supported_of_factors {f : X → Y → Bool} {H : Type w} [Fintype H]
    (x : X → H → ℝ) (y : Y → H → ℝ)
    (hx : ∀ i, x i ⬝ᵥ x i ≤ 1) (hy : ∀ j, y j ⬝ᵥ y j ≤ A^2)
    (hxy : ∀ i j, x i ⬝ᵥ y j = if f i j then -1 else 1) :
    Supported f A := by
  let e := Fintype.equivFin H
  intro I J _ _ l p
  apply affordable
  refine ⟨Fin (Fintype.card H),inferInstance,fun i k => x (l i) (e.symm k),
    fun j k => y (p j) (e.symm k),?_,?_,?_⟩
  · intro i
    exact (e.symm.sum_comp (fun h => x (l i) h*x (l i) h)).trans_le (hx _)
  · intro j
    exact (e.symm.sum_comp (fun h => y (p j) h*y (p j) h)).trans_le (hy _)
  intro i j
  exact (e.symm.sum_comp (fun h => x (l i) h*y (p j) h)).trans (hxy _ _)

theorem supported_of_price {I J : Type} {f : I → J → Bool}
    (h : Blend.Price (Paths.signed f) A) : Supported f A := by
  obtain ⟨H,inst,x,y,hx,hy,hxy⟩ := h
  exact supported_of_factors x y hx hy hxy

theorem Supported.bound [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (h : Supported f A) {r : ℕ} (hf : (commMatrix f).rank ≤ r) {b : ℝ}
    (hb : ∀ (I J : Type) [Fintype I] [Fintype J] (g : I → J → Bool),
      (commMatrix g).rank ≤ r → Affordable g A → log ((detCommComplexity g:ℝ)+1) ≤ b) :
    log ((detCommComplexity f:ℝ)+1) ≤ b := by
  let e := Fintype.equivFin X
  let g := Fintype.equivFin Y
  let F := fun i j => f (e.symm i) (g.symm j)
  have hr : (commMatrix F).rank = (commMatrix f).rank :=
    (commMatrix f).rank_submatrix e.symm g.symm
  obtain ⟨P,he,hd⟩ := computes_min F
  obtain ⟨Q,hq,hQ⟩ := pull_protocol P e g
  have hmin : detCommComplexity f ≤ detCommComplexity F := by
    apply Nat.sInf_le
    refine ⟨Q,?_,hq.trans_le hd⟩
    funext x y
    simp only [hQ,he,F,Equiv.symm_apply_apply]
  exact (Real.log_le_log (by positivity) (add_le_add_left (Nat.cast_le.mpr hmin) 1)).trans
    (hb _ _ F (hr.trans_le hf) (h _ _ e.symm.toEmbedding g.symm.toEmbedding))

theorem leading_all (hc : √8 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → ∀ A : ℝ, Supported f A →
          log ((detCommComplexity f:ℝ)+1) ≤ C*√(shift r) + c*profile (A^2) := by
  obtain ⟨C,hC,ht⟩ := leading hc
  refine ⟨C,hC,?_⟩
  intro r X Y _ _ f hf A hA
  exact hA.bound hf (fun I J _ _ g hg => ht r I J g hg A)

theorem factors (hc : √8 < c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
        (commMatrix f).rank ≤ r → ∀ A : ℝ, ∀ (H : Type w) [Fintype H]
          (x : X → H → ℝ) (y : Y → H → ℝ),
            (∀ i, x i ⬝ᵥ x i ≤ 1) → (∀ j, y j ⬝ᵥ y j ≤ A^2) →
            (∀ i j, x i ⬝ᵥ y j = if f i j then -1 else 1) →
              log ((detCommComplexity f:ℝ)+1) ≤ C*√(shift r) + c*profile (A^2) := by
  obtain ⟨C,hC,ht⟩ := leading_all.{u,v} hc
  refine ⟨C,hC,?_⟩
  intro r X Y _ _ f hf A H _ x y hx hy hxy
  exact ht r X Y f hf A (supported_of_factors x y hx hy hxy)

end LogRank.Willow
