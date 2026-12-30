module

public import LogRank.TileDigitsLift

/-! Only the support of each independent sum is needed. Its largest
atom gives a count, and every label in it can be lifted separately. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} {d : ℝ}

omit [AddCommGroup G] in
private def digitWords (q : Spread.Law G) (n : ℕ) : Spread.Law (Fin n → G) :=
  ⟨fun z => ∏ i, q.val (z i), fun _ => prod_nonneg (fun _ _ => Spread.nn q _),by
    rw [← Fintype.prod_sum (fun _ : Fin n => fun u : G => q.val u)]
    simp [Spread.total]⟩

omit [AddCommGroup G] in
private theorem digit_card (p : Spread.Law G) (hd : ∀ u, p.val u ≤ Real.exp (-d)) :
    Real.exp d ≤ ((Spread.supp p).card:ℝ) := by
  have h := sum_le_card_nsmul (Spread.supp p) _ _ (fun u _ => hd u)
  rw [Spread.sum_supp,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _),one_mul] at h
  exact h

theorem digit_support (q : Spread.Law G)
    (hd : ∀ u : G, (∑ z : Fin n → G,
      if ∑ i, z i = u then ∏ i, q.val (z i) else 0) ≤ Real.exp (-d)) :
    ∃ B : Finset G, Real.exp d ≤ (B.card:ℝ) ∧
      ∀ b : ↥B, ∃ z : Fin n → G, (∏ i, q.val (z i)) ≠ 0 ∧ ∑ i, z i = b.val := by
  let p := digitWords q n
  let f (z : Fin n → G) := ∑ i, z i
  refine ⟨Spread.supp (Spread.law p f),digit_card _ hd,?_⟩
  intro b
  obtain ⟨z,hz,he⟩ := Spread.law_witness (p := p) (f := f) (Spread.mem_supp.mp b.property)
  exact ⟨z,hz.ne',he⟩

end LogRank.Tile
