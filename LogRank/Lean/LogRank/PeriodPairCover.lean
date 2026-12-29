module

public import LogRank.PeriodLeaves

/-! Dependence on the public direction only. The two leaf indices may be chosen interactively. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {h c m L : ℕ} {f : X → Y → Bool} {A S T : Finset X} {B V : Finset Y}

abbrev Codes (c : ℕ) := Fin (2^c) × Fin (2^c)

theorem paired_spaces (ha : A.Nonempty) (hn : ¬ Drop f A B L)
    (hL : 2 * size f A B * 2^c ≤ 2^L) {g : Y → Y}
    (hc : Computes (Translates.change g f) c) :
    ∃ U : Codes c → Angle.Functions A, (∀ i, 8 * finrank ℝ (U i) ≤ size f A B) ∧
      ∀ y ∈ B, g y ∈ B → balanced f A (size f A B) y (g y) → ∃ i, col f A y ∈ U i := by
  obtain ⟨U,hu,hu'⟩ := leaves ha hn hL (hc.covers false)
  obtain ⟨V,hv,hv'⟩ := leaves ha hn hL (hc.covers true)
  refine ⟨fun i => U i.1 ⊔ V i.2,?_,?_⟩
  · intro i
    change 8 * finrank ℝ ↥(U i.1 ⊔ V i.2) ≤ size f A B
    have h₁ := hu i.1
    have h₂ := hv i.2
    have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (U i.1) (V i.2)
    omega
  intro y hy hz he
  obtain ⟨i,hi⟩ := hu' y hy hz (he false)
  obtain ⟨j,hj⟩ := hv' y hy hz (he true)
  exact ⟨(i,j),double_member _ _ hi hj⟩

theorem projected_spaces (ha : A.Nonempty) (hn : ¬ Drop f A B L)
    (hL : 2 * size f A B * 2^c ≤ 2^L) {g : Y → Y}
    (hc : Computes (Translates.change g f) c)
    (a : Fin (size f A B) → A) (M : Matrix (Fin (size f A B)) (Fin (size f A B)) ℝ) :
    ∃ U : Codes c → Angle.Functions (Fin (size f A B)),
      (∀ i, 8 * finrank ℝ (U i) ≤ size f A B) ∧
      ∀ y ∈ B, g y ∈ B → balanced f A (size f A B) y (g y) →
        ∃ i, dir (M *ᵥ coords f a y) ∈ U i := by
  obtain ⟨U,hu,hc'⟩ := paired_spaces ha hn hL hc
  let D := M.mulVecLin.comp (LinearMap.funLeft ℝ ℝ a)
  refine ⟨fun i => (U i).map D,fun i =>
    (Nat.mul_le_mul_left 8 (Submodule.finrank_map_le D (U i))).trans (hu i),?_⟩
  intro y hy hz he
  obtain ⟨i,hi⟩ := hc' y hy hz he
  exact ⟨i,Submodule.smul_mem _ _ (Submodule.mem_map.mpr ⟨_,hi,rfl⟩)⟩

end LogRank.Periods
