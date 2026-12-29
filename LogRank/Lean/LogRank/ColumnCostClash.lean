module

public import LogRank.ColumnCostTest

/-! Find a common column where both answers survive and perform one test on the surviving rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable [Fintype I] {f : X → Y → Bool} {z : Matrix X Z ℝ} {P : Matrix Z Z ℝ}
  {A : Y → Matrix I Z ℝ} {G : X → Finset Y} {S T U : Finset X} {a p j : ℕ}

open Abundant
omit [Fintype X] in
theorem clash [Nonempty Y] (ht : T.Nonempty) (hz : StatePick.Stable (kept z P) k T (n+1))
    (hh : Signal f z A G k) (hp : ∀ x ∈ T, Fintype.card Y ≤ 2^q*(G x).card)
    (hl : ∀ x ∈ T, scale q n * (loss A k (z x-P *ᵥ z x)).card ≤ Fintype.card Y)
    (hb : ∀ w, 8*2^q*(bad (Function.swap f) T a w).card ≤ Fintype.card Y)
    (hq : q+2 ≤ n) (ha : a ≤ 2^n) : False := by
  let E := fun x => loss A k (z x-P *ᵥ z x)
  obtain ⟨D,hd,hD⟩ := few (E := E) ht hl
  let B := bad (Function.swap f) T a
  have hs : 2*2^q*((B false ∪ B true) ∪ D).card ≤ Fintype.card Y := by
    refine (Nat.mul_le_mul_left _ ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))).trans ?_
    have h₀ : 8*2^q*(B false).card ≤ Fintype.card Y := hb false
    have h₁ : 8*2^q*(B true).card ≤ Fintype.card Y := hb true
    rw [mul_assoc] at h₀ h₁ hd
    rw [mul_assoc]
    simp only [mul_add]
    omega
  obtain ⟨y,hy,hc⟩ := many ht _ hs hp
  obtain ⟨w,S,hS,h₀,hw⟩ := bit hc f
  have hn : y ∉ B w := by
    intro h
    apply hy
    apply mem_union_left
    cases w
    · exact mem_union_left _ h
    · exact mem_union_right _ h
  have hi : T.card ≤ a*missed (Function.swap f) T w y := by
    by_contra! hv
    exact hn (mem_filter.mpr ⟨mem_univ _,hv⟩)
  let U := T.filter (fun x => f x y ≠ w)
  let W := T.filter (fun x => y ∈ E x)
  have hl' : 2*2^n*W.card ≤ T.card := hD y fun h => hy (mem_union_right _ h)
  have hu : T.card ≤ 2^n*U.card := hi.trans (Nat.mul_le_mul_right _ ha)
  have h₁ := trim (h₀.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) hq))) hl'
  have h₂ := trim hu hl'
  have hn' := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (ht.card_pos.trans_le h₁))
  apply hz _ (sdiff_subset.trans hS) _ (sdiff_subset.trans (filter_subset _ _)) h₁ h₂
  apply trial (b := w) (y := y) hh hn' (fun _ h => hw _ (mem_sdiff.mp h).1)
    (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2)
  intro i h hv
  rcases mem_union.mp h with h|h
  · exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hS (mem_sdiff.mp h).1,hv⟩)
  exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,hv⟩)

end LogRank.ColumnCost
