module

public import RankCompetition.TR05.JetTerminalPiece

/-!
Reserve u coefficient positions for the hidden motions. The other positions
carry a basis on the high coordinates, prescribed through cumulative sums.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

open Circuit

namespace Hidden

variable {a b N u k L s : ℕ}

theorem vacancies (hN : N = (a-s)+u) (hu : 0 < u)
    (d : Fin (u-1) → ℕ) (hi : Function.Injective d)
    (hd : ∀ i, 1 ≤ d i ∧ d i+1 < N) :
    ∃ f : Fin (a-s) → ℕ, Function.Injective f ∧
      (∀ x, f x < N) ∧ (∀ x, f x ≠ N-1) ∧ (∀ l x, f x ≠ N-1-d l) := by
  let h (i : Fin (u-1)) := N-1-d i
  have hj : Function.Injective h := by
    intro i j e
    have := hd i
    have := hd j
    apply hi
    unfold h at e
    omega
  have hm : N-1 ∉ univ.image h := by
    intro he
    obtain ⟨i,_,e⟩ := mem_image.mp he
    have := hd i
    unfold h at e
    omega
  let S := insert (N-1) (univ.image h)
  have hs : S ⊆ range N := by
    intro n hn
    rw [mem_range]
    rcases mem_insert.mp hn with rfl | hn
    · omega
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    unfold h
    omega
  let T := range N \ S
  have hc : T.card = a-s := by
    rw [show T = range N \ S from rfl, card_sdiff_of_subset hs, card_range]
    unfold S
    rw [card_insert_of_notMem hm, card_image_of_injective _ hj, card_univ, Fintype.card_fin]
    omega
  let e : Fin (a-s) ≃ ↥T :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hc])
  have he (x : Fin (a-s)) : (e x).val ∈ range N ∧ (e x).val ∉ S :=
    mem_sdiff.mp (e x).property
  refine ⟨fun x => (e x).val, fun _ _ eq => e.injective (Subtype.ext eq),
    fun x => mem_range.mp (he x).1, ?_, ?_⟩
  · intro x hx
    exact (he x).2 (mem_insert.mpr (.inl hx))
  · intro l x hx
    exact (he x).2 (mem_insert.mpr (.inr (mem_image.mpr ⟨l,mem_univ _,hx.symm⟩)))

def offset (x : Fin a) (hx : s ≤ x.val) : Fin (a-s) := ⟨x.val-s, by omega⟩

def mark (f : Fin (a-s) → ℕ) (m : ℕ) (x : Fin a) : ℝ :=
  if h : s ≤ x.val then if f (offset x h) = m then 1 else 0 else 0

theorem mark_zero {f : Fin (a-s) → ℕ} {m : ℕ} (hm : ∀ x, f x ≠ m)
    (x : Fin a) (hx : s ≤ x.val) : mark f m x = 0 := by
  rw [mark, dite_eq_left hx, ite_eq_right (hm _)]

theorem mark_basis {f : Fin (a-s) → ℕ} (hi : Function.Injective f)
    (x : Fin a) (hx : s ≤ x.val) (y : Fin a) (hy : s ≤ y.val) :
    mark f (f (offset x hx)) y = basisPoint x y := by
  rw [mark, dite_eq_left hy]
  by_cases h : y = x
  · subst y
    simp [basisPoint]
  · have hd : f (offset y hy) ≠ f (offset x hx) := by
      intro e
      have := congrArg Fin.val (hi e)
      apply h
      apply Fin.ext
      simp only [offset] at this
      omega
    rw [ite_eq_right hd]
    simp [basisPoint, h]

end Hidden

end RankCompetition.TR05.Jet.Terminal
