module
public import RootApproximation
public import RootProper

/-! The root obstruction at infinity for an arbitrary missing pivot.
No centering of the register space and no prescribed values of e and n are used. -/
@[expose] public section
namespace MF25.ChapterSix.RootGeneral
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

open Polynomial
open scoped Polynomial

namespace Frame
variable (a : Frame) {n : ℕ} {Y : ℝ[X]}

theorem root_residue (hn : 1 < n) (hy : Y ∈ a.level n) (hm : Y.coeff (n*a.h) = 1) :
    residue n a.h Y = 0 := by
  obtain ⟨U,_,hp,ht,hlo⟩ := a.approximation hn hy hm
  have room' := room (show 0 < a.h by have := a.size_h;omega) hn
  have cut : (n-1)*a.h + a.h = n*a.h := by
    rw [← Nat.succ_mul,show (n-1).succ = n by omega]
  have hh : 0 < n := by omega
  have agree : ∀ k ≤ a.h+1,
      PowerSeries.coeff k ((series n (reversed (n*a.h) Y))^n) =
      PowerSeries.coeff k ((reversed a.h (a.H+U))^n) := by
    intro k hk
    rw [series_pow hh (reversed_top hm),← reversed_pow hp,
      reversed_coeff _ (hk.trans room'),reversed_coeff _ (hk.trans room')]
    exact sub_eq_zero.mp (by rw [← coeff_sub]; exact hlo.eq_coeff _ (by omega))
  rw [residue,root_agree (series_zero n _) (reversed_top ht) hh (a.h+1) agree,
    reversed,Polynomial.coeff_coe,coeff_reflect,revAt_eq_self_of_lt (by omega : a.h < a.h+1)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The actual root exists, is unique after fixing the leading term, and has
zero coefficient at X⁻¹. The rational equation is proper even among monic
targets of degree n h. -/
theorem root_obstruction (hn : 1 < n) (hy : Y ∈ a.level n)
    (hd : Y.natDegree = n*a.h) (hm : Y.Monic) :
    (∃! L : PowerSeries ℝ, PowerSeries.coeff 0 L = 1 ∧ L^n = reversed (n*a.h) Y) ∧
    (∀ L : PowerSeries ℝ, PowerSeries.coeff 0 L = 1 → L^n = reversed (n*a.h) Y →
      PowerSeries.coeff (a.h+1) L = 0) ∧
    residue n a.h Y = 0 ∧
    equation n a.h ≠ 0 ∧ MvPolynomial.aeval (slots (n*a.h) Y) (equation n a.h) = 0 ∧
    ∃ Z : ℝ[X], Z.natDegree = n*a.h ∧ Z.Monic ∧
      MvPolynomial.aeval (slots (n*a.h) Z) (equation n a.h) = 1/(n:ℝ) := by
  have pos : 0 < n := by omega
  have hh : 0 < a.h := by have := a.size_h;omega
  have ht := hm.coeff_natDegree
  rw [hd] at ht
  have zero := a.root_residue hn hy ht
  have hz := reversed_top ht
  refine ⟨formal_root pos hz,?_,zero,equation_nonzero hh hn,
    (equation_value n a.h hd.le).trans zero,?_⟩
  · intro L hL hp
    have eq : L = series n (reversed (n*a.h) Y) :=
      (formal_root pos hz).unique ⟨hL,hp⟩ ⟨series_zero n _,series_pow pos hz⟩
    rw [eq]
    exact zero
  obtain ⟨deg,lead⟩ := shifted_head hh hn
  exact ⟨shifted a.h n,deg,by rw [Monic.def,← coeff_natDegree,deg,lead],
    (equation_value n a.h deg.le).trans (shifted_value hh hn)⟩

end Frame
#print axioms Frame.root_residue
#print axioms Frame.root_obstruction
end
end MF25.ChapterSix.RootGeneral
