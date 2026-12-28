module

public import Packing.Sampling

@[expose] public section
namespace MultiplicationBudget.Packing
open Polynomial CutRanks Variations
noncomputable section

variable {A : Finset ℕ} {g s B u H : ℕ} {f : ℕ → Finset ℕ}

namespace Groups

variable (h : Groups A B g s u f)

lemma beyond {j : ℕ} (hj : j < u) (hg : 0 < g) (hs : 0 < s) (i : Fin s) :
    2^B*maximum f j < h.high j i :=
  h.distinct j (j+1) (Nat.lt_succ_self _) hj _ (h.peak_mem hg hs hj.le) _ (h.high_mem hj i)

lemma low_le (hg : 0 < g) (hs : 0 < s) (j : ℕ) (hj : j < u) (k : Fin g) :
    h.low k ≤ maximum f j :=
  (Finset.le_sup (f := id) (h.low_mem k)).trans (h.low_step hg hs hj.le)

lemma separate (hg : 0 < g) (hs : 0 < s) (hh : 0 < H) (gap : 4*H ≤ 2^B) :
    Separate H u (maximum f) (jumps h.low h.high) := by
  constructor
  · intro j hj p
    have lo := h.low_le hg hs j hj p.1
    have hi := h.beyond hj hg hs p.2
    have le := Nat.mul_le_mul_right (maximum f j) gap
    have ge : maximum f j ≤ H * maximum f j := Nat.le_mul_of_pos_left _ hh
    rw [Nat.mul_assoc] at le ⊢
    unfold jumps
    omega
  · intro j hj p
    exact (Nat.sub_le ..).trans (Finset.le_sup (f := id) (h.high_mem hj p.2))
  intro j hj
  have hd := h.distinct j (j+1) (Nat.lt_succ_self _) hj _
    (h.peak_mem hg hs hj.le) _ (h.peak_mem hg hs hj)
  exact (Nat.mul_le_mul_right _ (show 2 ≤ 2^B by omega)).trans hd.le

end Groups

/-- Finite concentration bound. The law uses just one random label per
draw. The depth threshold and the two error terms are explicit. -/
theorem small_ball (h : Groups A B g s u f) (hg : 0 < g) (hs : 0 < s)
    (hu : 0 < u) (hh : 0 < H) (gap : 4*H ≤ 2^B) :
    ∃ x : Label u (Fin g) (Fin s) → ℕ,
      (∀ i, x i ∈ A) ∧
      (∀ a, atom x a ≤ (1/((u:ℝ)*s)+1/(g:ℝ))/2) ∧
      ∀ L : ℕ, factorCost H * u ≤ L → ∀ a : ℕ,
        atom (samples x L) a ≤ (3/4:ℝ)^L + 4*((1/(g:ℝ))*(2/(H:ℝ))^u) := by
  let : NeZero g := ⟨hg.ne'⟩
  let : NeZero s := ⟨hs.ne'⟩
  let : NeZero H := ⟨hh.ne'⟩
  let : NeZero u := ⟨hu.ne'⟩
  refine ⟨trial u h.low h.high,h.draws,?_,?_⟩
  · intro a
    simpa only [Fintype.card_fin] using trial_small h.low_inj h.high_inj a
  intro L many a
  have small (k : Fin g) : h.low k ≤ maximum f 0 := Finset.le_sup (f := id) (h.low_mem k)
  have side : ∀ j < u, ∀ k i, h.low k ≤ h.high j i := by
    intro j hj k i
    exact (h.low_le hg hs _ hj k).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^B)).trans (h.beyond hj hg hs i).le)
  simpa only [Fintype.card_fin] using dispersion small h.low_inj side
    (h.separate hg hs hh gap) many a

end
end MultiplicationBudget.Packing
