module

public import PairLaurent.Root

/-! PAIR-CHARTS. The exact Laurent residue of the B head and its additive row-fifteen correction. -/
@[expose] public section
namespace MultiplicationBudget.PairLaurent
open Filter Topology Set Polynomial
noncomputable section

open MeanPair

variable {u v : PS} {m n : ℕ} {G D P : ℝ[X]}

def drop5 (F : ℝ[X]) (n : ℕ) := F.coeff (n-5)-F.coeff (n-2)*F.coeff (n-3)

def errorB (G D : ℝ[X]) := 2*drop5 D 12-drop5 G 20+
  (2*D.coeff 10-G.coeff 18)*(2*D.coeff 9-G.coeff 17)

def corrected (G D : ℝ[X]) := G+C (errorB G D)*X^15

theorem residue_B (hg : Centered 20 G) (hd : Centered 12 D) :
    PowerSeries.coeff 5 (reverseAt 24 (D^2) * (reverseAt 20 G)⁻¹) = errorB G D := by
  have h := center_of_head hd (by decide)
  have hh := (h.mul h).quotient (center_of_head hg (by decide))
  obtain ⟨ha,hb,hc⟩ := h.drops h
  rw [ha,hb,hc] at hh
  rw [sq,reverse_mul hd.degree.le hd.degree.le]
  refine hh.trans ?_
  simp only [logFive,atRow,errorB,drop5,
    reverse_coeff (by decide : 2 ≤ 12), reverse_coeff (by decide : 3 ≤ 12),
    reverse_coeff (by decide : 5 ≤ 12), reverse_coeff (by decide : 2 ≤ 20),
    reverse_coeff (by decide : 3 ≤ 20), reverse_coeff (by decide : 5 ≤ 20)]
  norm_num
  ring

theorem polynomial_B (hg : Centered 20 G) (hd : Centered 12 D) :
    (D^2-G*quotient 20 (D^2) G).coeff 19 = errorB G D := by
  have h : Top 12 D := ⟨hd.degree.le,hd.coeff⟩
  exact (quotient_series (n := 20) h.square ⟨hg.degree.le,hg.coeff⟩
    (by decide)).symm.trans (residue_B hg hd)

def errorC (P D : ℝ[X]) := drop5 P 24 / 2 - drop5 D 8 +
  (P.coeff 22/2-D.coeff 6)*(P.coeff 21/2-D.coeff 5)

theorem residue_C (hp : Centered 24 P) (hd : Centered 8 D) (hu : Root24 P u) :
    PowerSeries.coeff 5 (u*(reverseAt 8 D)⁻¹) = errorC P D := by
  have hh := (hu.center hp).quotient (center_of_head hd (by decide))
  obtain ⟨ha,hb,hc⟩ := hu.drops hp
  rw [ha,hb,hc] at hh
  refine hh.trans ?_
  simp only [logFive,atRow,errorC,drop5,
    reverse_coeff (by decide : 2 ≤ 24), reverse_coeff (by decide : 3 ≤ 24),
    reverse_coeff (by decide : 5 ≤ 24), reverse_coeff (by decide : 2 ≤ 8),
    reverse_coeff (by decide : 3 ≤ 8), reverse_coeff (by decide : 5 ≤ 8)]

end
end MultiplicationBudget.PairLaurent
