module

public import LogRank.AlignedBlock

/-! A one-unit separation of the colors is sufficient. Both the
approximation and the real-valued target may depend on the prior. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

def Separates (f : X → Y → Bool) (L : ℕ) : Prop :=
  ∀ (b : Bool) (p : X → ℝ) (q : Y → ℝ),
    Law p → Law q → (∀ x, 0 < p x) → (∀ y, 0 < q y) →
      ∃ S A, Margin f b S ∧ Pays p q A L ∧ remainder (S-A) p q ≤ (L:ℝ)^2

omit [Nonempty X] [Nonempty Y] in
theorem Fits.separates (h : Fits f L) : Separates f L := by
  intro b p q hp hq hl hr
  obtain ⟨A,ha,he⟩ := h b p q hp hq hl hr
  exact ⟨_,A,margin_yes f b,ha,he⟩

omit [Nonempty X] [Nonempty Y] in
theorem Separates.transfer (h : Separates f L) (l : I → X) (r : J → Y) :
    Separates (fun i j => f (l i) (r j)) (4*L) := by
  let _ := Nonempty.map l (inferInstance : Nonempty I)
  let _ := Nonempty.map r (inferInstance : Nonempty J)
  intro b a c ha hc hs ht
  obtain ⟨p,tx⟩ := lift_law l ha hs
  obtain ⟨q,ty⟩ := lift_law r hc ht
  obtain ⟨S,A,hS,hA,he⟩ := h b p q tx.full ty.full tx.target ty.target
  refine ⟨fun i j => S (l i) (r j),fun i j => A (l i) (r j),fun i j => hS _ _,?_,?_⟩
  · push_cast
    exact hA.transfer tx ty
  apply (tx.remainder_le ty (S-A)).trans
  push_cast
  nlinarith only [he,sq_nonneg (L:ℝ)]

theorem Separates.excludes (h : Separates f L) (e : Aligned f b p q H)
    (hh : 2*L < H) : False := by
  obtain ⟨S,A,hs,ha,he⟩ := h b p q e.left e.right e.rows e.cols
  have ht := e.rigidity hs ha (Nat.cast_le.mpr (by omega))
  have hm : ((L:ℝ) + L) < H := by exact_mod_cast (show L + L < H by omega)
  have hu : (L:ℝ)^2 < ((H:ℝ)-L)^2 :=
    pow_lt_pow_left₀ (by linarith only [hm]) (by positivity) (by decide)
  exact hu.not_ge (ht.trans he)

end LogRank.Signal
