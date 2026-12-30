module

public import LogRank.LayersCompact
public import LogRank.LayersMinimax

/-! Boundedness, an exact linear price test and simultaneous feasibility. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
open LogRank.Halo
variable {X Y I J : Type} {n d r k : ℕ} {f : X → Y → Bool}
variable {U V : Submodule ℝ (X → ℝ)}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

variable [Fintype X]

theorem entry_bound (h : E.PosSemidef) (hb : ∀ i, E i i ≤ 1) (i j : X) :
    E i j ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨M,hM⟩ := frame h
  have hi := hb i
  have hj := hb j
  rw [← hM, gram_entry] at hi hj
  rw [← hM, gram_entry]
  have hm := Angle.nn (M i - M j)
  have hp := Angle.nn (M i + M j)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (M j) (M i)] at hm
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (M j) (M i)] at hp
  constructor <;> linarith

omit [Fintype X] in
theorem compact_box (X : Type) :
    IsCompact {M : Matrix X X ℝ | ∀ i j, M i j ∈ Set.Icc (-1 : ℝ) 1} := by
  let S := fun _ : X => Set.Icc (-1 : ℝ) 1
  have h : IsCompact {z : X → ℝ | ∀ j, z j ∈ S j} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  exact isCompact_pi_infinite (X := fun _ : X => X → ℝ)
    (s := fun _ : X => {z : X → ℝ | ∀ j, z j ∈ S j}) fun _ => h

theorem compact_feasible (f : X → Y → Bool) (V U : Submodule ℝ (X → ℝ)) :
    IsCompact (feasible f V U) := by
  apply ((compact_box X).prod (compact_box X)).of_isClosed_subset (closed_feasible f V U)
  rintro q ⟨h,_,_,hs⟩
  have ht (i : X) : q.1 i i + q.2 i i ≤ 1 := by
    rw [← hs]
    exact single_le_sum (f := fun k => q.1 k k + q.2 k k)
      (fun k _ => add_nonneg h.left.diag_nonneg h.right.diag_nonneg) (mem_univ i)
  exact ⟨entry_bound h.left (fun i =>
    (le_add_of_nonneg_right h.right.diag_nonneg).trans (ht i)),
    entry_bound h.right (fun i => (le_add_of_nonneg_left h.left.diag_nonneg).trans (ht i))⟩

omit [Fintype X] in
def loss (X : Type) (a : ℝ) : Pair X →ₗ[ℝ] (X → ℝ) where
  toFun q i := q.1 i i - a * q.2 i i
  map_add' q p := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, Pi.add_apply]
    ring
  map_smul' t q := by
    ext i
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring

theorem select (h : ∀ p : X → ℝ, (∀ i, 0 < p i) →
    ∃ q ∈ feasible f V U, ∑ i, p i * (q.1 i i - a * q.2 i i) ≤ 0) :
    ∃ q ∈ feasible f V U, ∀ i, q.1 i i ≤ a * q.2 i i := by
  have hm := minimax ((convex_feasible f V U).linear_image (loss X a))
    ((compact_feasible f V U).image (loss X a).continuous_of_finiteDimensional)
  have hs : ∀ p : X → ℝ, (∀ i, 0 < p i) → ∃ z ∈ loss X a '' feasible f V U,
      ∑ i, p i * z i ≤ 0 := by
    intro p hp
    obtain ⟨q,hq,hc⟩ := h p hp
    exact ⟨_,⟨q,hq,rfl⟩,hc⟩
  obtain ⟨_,⟨q,hq,rfl⟩,he⟩ := hm hs
  exact ⟨q,hq,fun i => sub_nonpos.mp (he i)⟩

end LogRank.Layers
