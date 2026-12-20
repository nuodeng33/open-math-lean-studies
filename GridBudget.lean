module
public import GridKernel
@[expose] public section

/-! A score interval is assembled by disjoint concatenation. The induction
principle lets geometry lift the entire certificate, without asking another
trusted evaluator to traverse 20,724 angular/sign cells. -/
namespace MAIS.CoinLine.Mixed.Geometry.Grid

inductive Budget : ℕ → ℕ → ℕ → Prop
  | zero (l h) : Budget l h 0
  | append {l h a n} (ha : l ≤ key a) (hb : key a < h)
      (hs : Budget l (key a) n) : Budget l h (score a+n)
  | join {l mid h a b} (hl : l ≤ mid) (hh : mid ≤ h)
      (ha : Budget l mid a) (hb : Budget mid h b) : Budget l h (a+b)

theorem from_scan (m code l h : ℕ) : Budget l h (scan m code l h) := by
  induction m generalizing code h with
  | zero => exact .zero _ _
  | succ m ih =>
    rw [scan]
    dsimp only
    by_cases hp : (decide (l ≤ key (code % 4294967296)) &&
        decide (key (code % 4294967296) < h)) = true
    · rw [if_pos hp]
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
      exact .append hp.1 hp.2 (ih _ _)
    · rw [if_neg hp]
      exact .zero _ _

theorem block (m code l h n : ℕ) (he : scan m code l h = n) : Budget l h n :=
  he ▸ from_scan m code l h

#print axioms block
end MAIS.CoinLine.Mixed.Geometry.Grid
