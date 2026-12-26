module

public import RankCompetition.NR01.ShadowPerimeterGain

/-!
# Reversing the interval of regular vertices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Perimeter

variable {r d : ℕ} [NeZero n] (F : Perimeter n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)} {p : Fin r}

def mirror : Perimeter n r d where
  size := F.size
  dim := F.dim
  pos := F.pos
  H := fun i => F.H (-i)
  U := fun i => F.U (-i-1)
  nonneg := fun _ => F.nonneg _
  row_nonneg := fun _ => F.row_nonneg _
  prod := by
    intro a i
    rw [F.prod,← slack_swap i a,shifted_slack,shifted_slack,
      show -i - (-a-1) = a+1-i by abel]

theorem mirror_block : i ∈ F.mirror.block U ↔ -i ∈ F.block U := by
  rw [F.mirror.mem_block,F.mem_block]
  rfl

theorem mirror_center : F.mirror.Center U i ↔ F.Center U (-i) := by
  simp only [Center,F.mirror_block]
  rw [show -(i-1) = -i+1 by abel,show -(i+1) = -i-1 by abel]
  tauto

theorem mirror_turn : F.mirror.Turn i ↔ F.Turn (-i) :=
  exists_congr fun _ => F.mirror_center

theorem mirror_ready (h : F.ready (-i)) : F.mirror.ready i := by
  refine ⟨h.1,?_⟩
  intro s hs
  obtain ⟨j,hj⟩ := h.2 _ hs
  refine ⟨-j,?_⟩
  change s ∉ F.A (- -j) ∧ (F.A (-i)).erase s ⊆ F.A (- -j)
  rw [neg_neg]
  exact hj

theorem row_mirror_ready (h : F.dual.ready (-i-1)) : F.mirror.dual.ready i := by
  refine ⟨h.1,?_⟩
  intro s hs
  obtain ⟨j,hj⟩ := h.2 _ hs
  refine ⟨-j-1,?_⟩
  change s ∉ F.dual.A (-(-j-1)-1) ∧ (F.dual.A (-i-1)).erase s ⊆ F.dual.A (-(-j-1)-1)
  rw [show -(-j-1)-1 = j by abel]
  exact hj

theorem double_ready (h : F.ready (i+1)) : F.dual.dual.ready i := by
  refine ⟨?_,?_⟩
  · change (F.A (i+1)).card = r+1-(r+1-d)
    rw [show r+1-(r+1-d) = d by have := F.dim;omega]
    exact h.1
  intro s hs
  obtain ⟨j,hj⟩ := h.2 _ hs
  refine ⟨j-1,?_⟩
  change s ∉ F.A (j-1+1) ∧ (F.A (i+1)).erase s ⊆ F.A (j-1+1)
  rw [sub_add_cancel]
  exact hj

theorem rear_gain (hn : 35 ≤ n) (hsize : 2*(d+1) < n)
    (hl : F.ready i) (hr : F.ready (i+1)) (ha : F.dual.ready (i+1))
    (hB : F.mirror.Band (-(i+1)-1)) (hi : ¬F.Turn (i+1))
    (hc : F.Center U i) (hp : p ∉ F.A i) (hpu : p ∈ U) : F.Gain i p := by
  let j := -(i+1)
  have hj : -j = i+1 := neg_neg _
  have hj' : -(j+1) = i := by unfold j;abel
  have he : F.mirror.Gain (j+1) p := by
    apply F.mirror.front_gain hn hsize _ _ hB _ _ _ _ hpu
    · exact F.mirror_ready (by rw [hj];exact hr)
    · exact F.mirror_ready (by rw [hj'];exact hl)
    · apply F.row_mirror_ready
      rw [show -(j-1)-1 = -j by abel,hj]
      exact ha
    · rw [F.mirror_turn,hj]
      exact hi
    · rw [F.mirror_center,hj']
      exact hc
    change p ∉ F.A (-(j+1))
    rw [hj']
    exact hp
  obtain ⟨y,hy,hg⟩ := he
  change F.H (-(j+1)) p < F.H (-y) p at hg
  refine ⟨-y,?_,hj' ▸ hg⟩
  rw [← hj']
  have hz (a : Fin n) : root a ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ (mul_ne_zero (hz (j+1)) (hz y))
  linear_combination root y * Restricted.invert_roots (j+1) + root (j+1) * Restricted.invert_roots y + hy

end Perimeter

end RankCompetition.NR01.Odd.Cubic
