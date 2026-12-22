module

public import StructureCompetition.IsolatedGaps.OldSpaces

/-! The three logarithmic drops of the full polynomial product, for all prefix parameters. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable (P : Prefix)

lemma top_log : logDrops 12 P.T = (P.h6 + P.d,P.h5 + P.e,P.h3-P.h6*P.h5-P.d*P.e) := by
  rw [Prefix.T,show 12 = 4*2+4*1 by decide,
    logDrops_mul (by decide) (by decide) P.octBlock P.lowBlock]
  change logDrops 8 P.H + logDrops 4 P.L = _
  rw [(prefix_drops P).1,(prefix_drops P).2]
  ext <;> simp
  ring

lemma twenty_log : logDrops 20 (twenty P) = logDrops 12 P.T + logDrops 8 P.H := by
  rw [twenty,show 20=4*3+4*2 by decide]
  exact logDrops_mul (by decide : 0<3) (by decide : 0<2) P.topBlock P.octBlock

lemma square_log : logDrops 24 (square P) = logDrops 12 P.T + logDrops 12 P.T := by
  rw [square,show 24=4*3+4*3 by decide]
  exact logDrops_mul (by decide : 0<3) (by decide : 0<3) P.topBlock P.topBlock

lemma fortyFour_log : logDrops 44 (fortyFour P) = logDrops 24 (square P) + logDrops 20 (twenty P) := by
  rw [fortyFour,show 44=4*6+4*5 by decide]
  exact logDrops_mul (by decide : 0<6) (by decide : 0<5) (square_block P) (twenty_block P)

theorem actual_log (l : Level) :
    logDrops l.degree (realProduct P l) =
      ((l.k:ℝ)*P.h6 + (l.k-1:ℝ)*P.d,
       (l.k:ℝ)*P.h5 + (l.k-1:ℝ)*P.e,
       (l.k:ℝ)*(P.h3 - P.h6*P.h5) - (l.k-1:ℝ)*P.d*P.e) := by
  have h6 : logDrops 32 (realProduct P .six) = logDrops 20 (twenty P) + logDrops 12 P.T := by
    rw [realProduct,show 32=4*5+4*3 by decide]
    exact logDrops_mul (by decide : 0<5) (by decide : 0<3) (twenty_block P) P.topBlock
  have h8 : logDrops 56 (realProduct P .eight) = logDrops 44 (fortyFour P) + logDrops 12 P.T := by
    rw [realProduct,show 56=4*11+4*3 by decide]
    exact logDrops_mul (by decide : 0<11) (by decide : 0<3) (fortyFour_block P) P.topBlock
  cases l
  · rw [show Level.six.degree = 32 by rfl,h6,twenty_log,top_log,(prefix_drops P).1]
    ext <;> norm_num [Level.k] <;> ring
  · rw [show Level.seven.degree = 44 by rfl,realProduct,fortyFour_log,square_log,twenty_log,
      top_log,(prefix_drops P).1]
    ext <;> norm_num [Level.k] <;> ring
  rw [show Level.eight.degree = 56 by rfl,h8,fortyFour_log,square_log,twenty_log,top_log,
    (prefix_drops P).1]
  ext <;> norm_num [Level.k] <;> ring

theorem log_formula (l : Level) (Y : ℝ[X]) :
    logDrops l.degree Y = (Y.coeff (l.degree - 2),Y.coeff (l.degree - 3),
    Y.coeff (l.degree - 5) - Y.coeff (l.degree - 2)*Y.coeff (l.degree - 3)) := by
  have h := l.degree_pos
  simp only [logDrops,logRows,head_coeff,revAt_le (by omega : 2 ≤ l.degree),
    revAt_le (by omega : 3 ≤ l.degree),revAt_le (by omega : 5 ≤ l.degree)]

theorem read_log (l : Level) (Y : ℝ[X]) (z β g : ℝ) :
    logDrops l.degree Y = (z,β,g - z*β) ↔
    Y.coeff (l.degree-2) = z ∧ Y.coeff (l.degree-3) = β ∧ Y.coeff (l.degree-5) = g := by
  rw [log_formula]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨rfl,rfl,by linarith⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl⟩

end

end StructureCompetition.IsolatedGaps
