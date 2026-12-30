module

public import LogRank.JointAddressMenuCore

/-! Restricting policies and extending the responses on a pair of
nonempty fibers by zero. The policy extension is chosen once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix PairBlock SlotMenu
open scoped Classical

variable {X Y A B : Type} {k : ℕ} {t : ℝ}

def onInputs (e : A → X) (d : B → Y) (a : Policy X Y k) : Policy A B k where
  I := a.I
  J := a.J
  P := a.P.submatrix e id
  Q := a.Q.submatrix d id
  unitP x := a.unitP (e x)
  unitQ y := a.unitQ (d y)
  boundP := (rank_submatrix_le _ _ _).trans a.boundP
  boundQ := (rank_submatrix_le _ _ _).trans a.boundQ

theorem onInputs_mem {F : X → Y → ℝ} {a : Policy X Y k} (e : A → X) (d : B → Y)
    (h : F ∈ attainable t a) :
    (fun i y => F (e i) (d y)) ∈ attainable t (onInputs e d a) :=
  ProductRate.pull (show Lift F a.P a.Q t from h) e d

def extendZero (p : X → Prop) (q : Y → Prop) (F : Subtype p → Subtype q → ℝ)
    (x : X) (y : Y) : ℝ :=
  if h : p x ∧ q y then F ⟨x,h.1⟩ ⟨y,h.2⟩ else 0

/-- The outside masks copy rows of the chosen policy on the fibers.
In particular, their ranks and the response price do not increase.
The extension works for all responses and all nonnegative prices. -/
theorem extendPolicy (p : X → Prop) (q : Y → Prop) [Nonempty (Subtype p)]
    [Nonempty (Subtype q)] (a : Policy (Subtype p) (Subtype q) k) :
    ∃ u : Policy X Y k,
      (∀ i x : Subtype p, u.P i.val ⬝ᵥ u.P x.val = a.P i ⬝ᵥ a.P x) ∧
      (∀ j y : Subtype q, u.Q j.val ⬝ᵥ u.Q y.val = a.Q j ⬝ᵥ a.Q y) ∧
      u.P.rank ≤ a.P.rank ∧ u.Q.rank ≤ a.Q.rank ∧
      ∀ t : ℝ, 0 ≤ t → ∀ F ∈ attainable t a, extendZero p q F ∈ attainable t u := by
  let e : X → Subtype p := Function.invFun Subtype.val
  let d : Y → Subtype q := Function.invFun Subtype.val
  have he (i : Subtype p) : e i.val = i := Function.leftInverse_invFun Subtype.val_injective i
  have hd (y : Subtype q) : d y.val = y := Function.leftInverse_invFun Subtype.val_injective y
  refine ⟨onInputs e d a,?_,?_,rank_submatrix_le _ _ _,rank_submatrix_le _ _ _,?_⟩
  · intro i x
    change a.P (e i.val) ⬝ᵥ a.P (e x.val) = _
    rw [he,he]
  · intro j y
    change a.Q (d j.val) ⬝ᵥ a.Q (d y.val) = _
    rw [hd,hd]
  intro t ht F hF
  have h : extendZero p q F = cut p q (fun x y => F (e x) (d y)) := by
    funext x y
    by_cases hxy : p x ∧ q y
    · have hx : e x = ⟨x,hxy.1⟩ := he ⟨x,hxy.1⟩
      have hy : d y = ⟨y,hxy.2⟩ := hd ⟨y,hxy.2⟩
      simp [extendZero,cut,hxy,hx,hy]
    simp [extendZero,cut,hxy]
  rw [h]
  exact cutLift p q ht (show Lift (fun x y => F (e x) (d y))
    (onInputs e d a).P (onInputs e d a).Q t from onInputs_mem e d hF)

/-- On this extension, zero padding is equivalent to the original lift
at each price. Restricting any proposed full response gives the converse. -/
theorem extendPolicy_iff (p : X → Prop) (q : Y → Prop) [Nonempty (Subtype p)]
    [Nonempty (Subtype q)] (a : Policy (Subtype p) (Subtype q) k) :
    ∃ u : Policy X Y k, u.P.rank ≤ a.P.rank ∧ u.Q.rank ≤ a.Q.rank ∧
      ∀ t : ℝ, 0 ≤ t → ∀ F, extendZero p q F ∈ attainable t u ↔ F ∈ attainable t a := by
  obtain ⟨u,hP,hQ,hp,hq,he⟩ := extendPolicy p q a
  refine ⟨u,hp,hq,?_⟩
  intro t ht F
  refine ⟨?_,he t ht F⟩
  intro hF
  obtain ⟨Z,_,L,D,hL,hD,h⟩ := ProductRate.pull
    (show Lift (extendZero p q F) u.P u.Q t from hF)
    (fun i : Subtype p => i.val) (fun y : Subtype q => y.val)
  refine ⟨Z,inferInstance,L,D,hL,hD,?_⟩
  intro i y j x
  have hh := h i y j x
  change L i j ⬝ᵥ D y x = extendZero p q F i.val y.val *
    (u.Q j.val ⬝ᵥ u.Q y.val) * (u.P x.val ⬝ᵥ u.P i.val) at hh
  rw [hP,hQ] at hh
  simpa only [extendZero,i.property,y.property,and_self,dite_true] using hh

end LogRank.JointAddress
