module

public import LogRank.TileDirections

/-! Select the retained set before testing any quotient, scale or coset. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

variable {S T : Finset X} {β : ℝ}

def fee (x : X → E) (β : ℝ) (S : Finset X) : ℝ :=
  β * totalPrice (grid x S) - log S.card

def Best (x : X → E) (β : ℝ) (S : Finset X) : Prop :=
  ∀ T : Finset X, T ⊆ S → T.Nonempty → fee x β S ≤ fee x β T

theorem choose (x : X → E) (β : ℝ) (hs : S.Nonempty) :
    ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧ fee x β T ≤ fee x β S ∧ Best x β T := by
  let P := S.powerset.filter Finset.Nonempty
  have h : S ∈ P := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hs⟩
  obtain ⟨T,ht,hh⟩ := exists_min_image P (fee x β) ⟨S,h⟩
  have ht' := mem_powerset.mp (mem_filter.mp ht).1
  exact ⟨T,ht',(mem_filter.mp ht).2,hh S h,fun U hu hv =>
    hh U (mem_filter.mpr ⟨mem_powerset.mpr (hu.trans ht'),hv⟩)⟩

variable [FiniteDimensional ℝ E]

theorem pick (h : Weak (grid x S)) (hb : 0 < β) (hs : S.Nonempty) :
    ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧ Best x β T ∧
      log S.card - log T.card ≤ 4*β*(dim (grid x S) : ℝ) * log 2 := by
  obtain ⟨T,ht,ht',he,hf⟩ := choose x β hs
  have hh : Weak (grid x T) := h.down (grid_mono x ht)
  refine ⟨T,ht,ht',hf,?_⟩
  unfold fee at he
  linarith only [he,mul_nonneg hb.le hh.total_nn,mul_le_mul_of_nonneg_left h.total_le hb.le]

theorem Best.charge [AddCommGroup G] [Fintype G] (h : Weak (grid x S)) (hb : 0 < β)
    (hs : Best x β S) (φ : grid x S →+ G)
    (hd : ∀ u : grid x S, φ u = 0 → ∃ v : grid x S, u = v+v)
    (hG : ∀ a : G, a+a = 0) (U : AddSubgroup G) (a : G) (o : ↥S)
    (ht : T ⊆ S) (hne : T.Nonempty)
    (hv : ∀ i : ↥S, i.val ∈ T → φ (shift x S o i) - a ∈ U) (j : ℕ) :
    β * (1/2:ℝ)^j *
      (price (grid x S) (j+1) - price (grid x S) j - log (Nat.card U)) ≤
        log S.card - log T.card := by
  have hp := grid_mono x ht
  have ha := h.mod_price φ hd hG U hp (grid_map ht φ U a o hv) j
  have he := hs T ht hne
  unfold fee at he
  calc
    _ ≤ β * ((1/2:ℝ)^j * (price (grid x S) (j+1) - price (grid x T) (j+1))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith only [ha]) (by positivity)) hb.le
    _ ≤ _ := by linarith only [he,mul_le_mul_of_nonneg_left (h.price_drop hp j) hb.le]

end LogRank.Tile
