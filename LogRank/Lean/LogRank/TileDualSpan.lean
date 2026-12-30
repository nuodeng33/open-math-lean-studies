module

public import LogRank.TileDual

/-! Restrict the complementary volume argument to the real span of
an independent list. The ambient space may be infinite dimensional. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k m : ℕ}
open Module

theorem dual_span_price (b : Fin n → E) (hi : LinearIndependent ℝ b)
    {l C : ℝ} (hl : 0 < l)
    (hmin : ∀ {t : ℕ} (v : Fin t → E), (∀ i, v i ∈ Submodule.span ℤ (Set.range b)) →
      LinearIndependent ℝ v → l^t ≤ mass v)
    (hmax : mass b ≤ C*l^n) (w : Fin k → Submodule.span ℝ (Set.range b))
    (hw : ∀ i j, ∃ z : ℤ, inner ℝ (w i : E) (b j) = z) (hw' : LinearIndependent ℝ w) :
    1 ≤ C*l^k*mass w := by
  let P := Submodule.span ℝ (Set.range b)
  let B := Basis.span hi
  let _ : FiniteDimensional ℝ P := Module.Finite.of_basis B
  have hB (i : Fin n) : (B i : E) = b i := by simp [B,Basis.span_apply]
  have hm : mass B = mass b := by simp [mass,Submodule.coe_inner,hB]
  have hwB (i j) : ∃ z : ℤ, inner ℝ (w i) (B j) = z := by
    rw [Submodule.coe_inner,hB]
    exact hw i j
  have hspan (x : P) (hx : x ∈ Submodule.span ℤ (Set.range B)) :
      (x : E) ∈ Submodule.span ℤ (Set.range b) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact Submodule.subset_span ⟨i,(hB i).symm⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx' hy' => exact Submodule.add_mem _ hx' hy'
    | smul a x _ hx' => exact Submodule.smul_mem _ a hx'
  refine dual_price B hl ?_ (C := C) (hm.trans_le hmax) w hwB hw'
  intro t u hu hu'
  have hli : LinearIndependent ℝ (fun i => (u i : E)) :=
    hu'.map' P.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  exact hmin (fun i => (u i : E)) (fun i => hspan _ (hu i)) hli

end LogRank.Tile
