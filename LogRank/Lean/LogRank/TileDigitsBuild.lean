module

public import LogRank.TileDigitsPack
public import LogRank.TileDigitsSupport

/-! The final layer is the least significant digit. Decoding this digit
allows a separate packing of the doubled prefix for each possible label. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset
open scoped Classical

variable {E G X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup G] [Fintype G] [Fintype X] {L : Submodule ℤ E} {R : ℝ}

private theorem digit_radius_step (R : ℝ) (a : ℕ → ℕ) (m : ℕ) :
    R^2/4 * (4:ℝ)^(m+1) * (∑ j ∈ range (m+1), (a j:ℝ)/4^j) =
      4 * (R^2/4 * (4:ℝ)^m * (∑ j ∈ range m, (a j:ℝ)/4^j)) + (a m:ℝ)*R^2 := by
  rw [sum_range_succ,pow_succ]
  field_simp
  ring

theorem digit_packing (π : L →+ G) (hG : ∀ u : G, u+u=0)
    (p : Spread.Law X) (x : X → L) (hx : ∀ i, ‖(x i:E)‖ ≤ R)
    (a : ℕ → ℕ) (d : ℕ → ℝ) (m : ℕ)
    (hd : ∀ j < m, ∀ u : G, (∑ z : Fin (a j) → G,
      if ∑ i, z i = u then ∏ i, (Spread.law p (fun i => π (x i))).val (z i)
      else 0) ≤ Real.exp (-d j)) :
    DigitPacking L (∑ j ∈ range m, d j)
      (R^2/4 * (4:ℝ)^m * ∑ j ∈ range m, (a j:ℝ)/4^j) := by
  induction m with
  | zero => simpa using DigitPacking.zero L
  | succ m ih =>
    have hf := ih (fun j hj => hd j (Nat.lt_succ_of_lt hj))
    obtain ⟨B,hb,hl⟩ := digit_support (Spread.law p (fun i => π (x i)))
      (hd m (Nat.lt_succ_self _))
    rw [sum_range_succ d,digit_radius_step]
    apply hf.append π hG B hb
    intro w b
    obtain ⟨z,hz,he⟩ := hl b
    obtain ⟨v,hv,hr⟩ := digit_lift π hG p x hx z hz w
    exact ⟨v,hv.trans he,hr⟩

omit [InnerProductSpace ℝ E] in
theorem DigitPacking.points {b c : ℝ} (h : DigitPacking L b c) (w : E) :
    ∃ S : Finset E, Real.exp b ≤ (S.card:ℝ) ∧
      ∀ y ∈ S, y ∈ L ∧ ‖w+y‖^2 ≤ ‖w‖^2+c := by
  obtain ⟨I,_,hi,hf⟩ := h
  obtain ⟨f,he⟩ := hf w
  let g : I ↪ E := f.trans (Function.Embedding.subtype (fun y => y ∈ L))
  refine ⟨univ.map g,?_,?_⟩
  · rwa [card_map,card_univ]
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hy
  exact ⟨(f i).property,he i⟩

end LogRank.Tile
