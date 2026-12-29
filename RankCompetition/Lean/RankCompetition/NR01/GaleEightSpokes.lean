module

public import RankCompetition.NR01.GaleEightPick

/-!
# Selecting a spoke for each polygon side
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n m : ℕ} [NeZero n] {p : Pair n m}

namespace Chart

variable (C : Chart p) {a b c : Label m} {i j : Fin n} {U X Y : Face m}

def Held (U : Face m) (j : Fin n) := ∀ k ∈ U, C.entry k j = 0

def Carries (U : Face m) (i : Fin n) :=
  Spoke C.plus C.slope U ∧ C.Held U i ∧ C.Held U (i+1)

omit [NeZero n] in
theorem zero_entry (i j : Fin n) (k : Label m)
    (hk : p.U i.rev (C.order k) ≠ 0) (hz : slack n i j = 0) : C.entry k j = 0 := by
  have he : p.image (p.H j) i.rev = 0 := by
    rw [p.image_H,column,← rev_entry,Fin.rev_rev,hz]
  exact (mul_eq_zero.mp (p.image_vanish (p.h_nn j) he (C.order k))).resolve_left hk

theorem spoke (hn : 3 ≤ n) (i : Fin n) : ∃ U, C.Carries U i := by
  let w (k : Label m) := p.U i.rev (C.order k) * C.x (C.order k)
  have hop (k l : Label m) (hk : 0 < w k) (hl : w l < 0) : C.plus k ≠ C.plus l := by
    have h₁ : 0 < C.x (C.order k) := pos_of_mul_pos_right hk (p.u_nn _ _)
    have h₂ : C.x (C.order l) < 0 := neg_of_mul_neg_right hl (p.u_nn _ _)
    rw [C.plus_pos.mpr h₁,C.plus_neg.mpr h₂]
    decide
  have hne : w ≠ 0 := by
    intro hw
    have hu : p.flip.H i.rev = 0 := by
      funext s
      obtain ⟨k,rfl⟩ := C.order.surjective s
      exact (mul_eq_zero.mp (show w k = 0 from congrFun hw k)).resolve_right (C.live _)
    have hm := p.flip.mass_H hn i.rev
    rw [hu,map_zero] at hm
    exact zero_ne_one hm
  have hz (v : Label m → ℝ) (hv : v ∈ kernel p) :
      ∑ k, p.U i.rev (C.order k) * v (C.order k) = 0 := by
    have h : p.image v = 0 := hv.2
    exact (Equiv.sum_comp C.order (fun k => p.U i.rev k * v k)).trans (congrFun h i.rev)
  have h₁ : ∑ k, w k * C.slope k = 0 := by
    rw [← hz C.y C.right]
    apply sum_congr rfl
    intro k _
    unfold w
    rw [slope,mul_assoc,mul_div_cancel₀ _ (C.live _)]
  obtain ⟨U,hU,hk⟩ := pick (s := C.plus) (t := C.slope) (w := w) C.sorted hop hne
    (hz _ C.left) h₁
  have he (k : Label m) (h : k ∈ U) := (mul_ne_zero_iff.mp (hk k h)).1
  exact ⟨U,hU,
    fun k h => C.zero_entry i i k (he k h) ((Odd.Cubic.zero_at hn).mpr (Or.inl rfl)),
    fun k h => C.zero_entry i (i+1) k (he k h) ((Odd.Cubic.zero_at hn).mpr (Or.inr rfl))⟩

end Chart

end RankCompetition.NR01.Gale.Small
