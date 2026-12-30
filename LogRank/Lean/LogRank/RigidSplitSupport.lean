module

public import LogRank.RigidSplitLarge

/-! Columns supported on k or more basis indices occupy a block
whose rank is bounded by the quadratic deficit times k/(k-1). -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers.Split

open Finset Matrix Module
open scoped Classical

variable {X Y : Type} {f : X → Y → Bool} {s : ℕ}

def block (f : X → Y → Bool) (P : Y → Prop) (x : X) (y : Subtype P) : Bool :=
  f x y.val

def supp (a : Fin s → ℝ) : Finset (Fin s) := univ.filter fun i => a i ≠ 0

theorem mem_supp {a : Fin s → ℝ} {i : Fin s} : i ∈ supp a ↔ a i ≠ 0 := by
  simp [supp]

theorem sign_prod (f : X → Y → Bool) (y : Y) :
    (Paths.signed f).col y * (Paths.signed f).col y = 1 := by
  ext x
  exact (sq (Paths.signed f x y)).symm.trans (Angle.sign_square f x y)

theorem basis_coordinates (f : X → Y → Bool) (c : Fin s → Y)
    (hc : Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) =
      Submodule.span ℝ (Set.range (Paths.signed f).col)) :
    ∃ b : Y → Fin s → ℝ, ∀ y,
      synthesis ((Paths.signed f).col ∘ c) *ᵥ b y = (Paths.signed f).col y := by
  have hm (y : Y) : (Paths.signed f).col y ∈
      Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) := by
    rw [hc]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose b hb using fun y => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hm y)
  exact ⟨b,fun y => (synth_sum _ _).trans (hb y)⟩

theorem active_rank [Fintype X] [Fintype Y] (f : X → Y → Bool) (c : Fin s → Y)
    (hi : LinearIndependent ℝ ((Paths.signed f).col ∘ c))
    (hc : Submodule.span ℝ (Set.range ((Paths.signed f).col ∘ c)) =
      Submodule.span ℝ (Set.range (Paths.signed f).col))
    {b : Y → Fin s → ℝ}
    (hb : ∀ y, synthesis ((Paths.signed f).col ∘ c) *ᵥ b y = (Paths.signed f).col y)
    (k : ℕ) :
    (Paths.signed (block f (fun y => k ≤ (supp (b y)).card))).rank * (k-1) ≤
      (1 + s.choose 2 - finrank ℝ (Halo.degree f 2)) * k := by
  let v := (Paths.signed f).col ∘ c
  let P (y : Y) := k ≤ (supp (b y)).card
  let w := (Paths.signed (block f P)).col
  have hv (i : Fin s) : v i * v i = 1 := sign_prod f (c i)
  have hw (j : Subtype P) : synthesis v *ᵥ b j.val = w j := hb j.val
  rw [← finrank_span_range_col]
  apply le_trans _ (Nat.mul_le_mul_right k (kernel_dim hv hc))
  apply large_rank hi hv (sign_prod (block f P)) hw
  intro y
  obtain ⟨e⟩ : Nonempty (Fin k ↪ ↥(supp (b y.val))) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact y.property)
  refine ⟨⟨fun i => (e i).val,fun _ _ he => e.injective (Subtype.ext he)⟩,?_⟩
  intro i
  exact mem_supp.mp (e i).property

end LogRank.Layers.Split
