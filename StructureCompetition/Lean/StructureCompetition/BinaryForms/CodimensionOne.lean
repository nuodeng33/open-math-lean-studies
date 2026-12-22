module

public import StructureCompetition.BinaryForms.InactiveForm

/-! A direct balance obstruction in codimension one. Only the two-axis cubic is stationary, and even it admits descent. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]}

theorem balanced_one_inactive (hd : 3≤d) (h : Balanced d P) (hn : Nonconstant d P)
    (hc : (contacts d P).ncard+1=d) : d=3 ∧ DoubleAxis d P := by
  obtain ⟨S,w,h⟩ := h
  rw [(h.complete hd hn).1,Set.ncard_coe_finset] at hc
  have hs : S.card=2 := by
    by_contra hv
    have hm : 3≤S.card := by omega
    obtain ⟨e,he⟩ := h.lift.pattern (by omega) hm
    rcases (h.admissible hm hn he).2 with ⟨_,_,ht⟩|⟨_,_,ht⟩
    · omega
    rw [Nat.even_iff] at ht
    omega
  refine ⟨by omega,?_⟩
  obtain ⟨s,t,he,rfl⟩ := Finset.card_eq_two.mp hs
  obtain ⟨_,_,ho,hp⟩ := h.double he (by omega)
  exact ⟨s,h.location s (by simp),t,h.location t (by simp),ho,
    _,_,h.sign s (by simp),h.sign t (by simp),hp⟩

theorem no_single_inactive (hd : 3≤d) (h : LocalMaximum d P) (hn : Nonconstant d P) :
    (contacts d P).ncard+1≠d := by
  intro hc
  obtain ⟨rfl,s,_,t,_,ho,a,b,ha,hb,rfl⟩ := balanced_one_inactive hd h.balanced hn hc
  exact cubic_not_maximal ho ha hb h

theorem cheb_not_maximal (hd : 3≤d) {a b : ℝ}
    (hb : cos (π/d)<b) (hu : b<1) (ha : |a|=1) (s : ℝ) :
    ¬LocalMaximum d (a • cheb d b s) := by
  obtain ⟨_,hn,_,hc⟩ := cheb_counts hd hb hu ha s
  exact fun h => no_single_inactive hd h hn hc

end
end StructureCompetition.BinaryForms
