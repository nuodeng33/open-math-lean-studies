module

public import MAISDecaySignLaw
public import MAISDecayTickets

@[expose] public section

/-! Verification of all four width-128 networks at the two stated decay
rates. Splitting a neuron leaves its mask, profile and strict tests intact. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay
open scoped Classical
variable {I J : Type} {j : Cell} {f : S5 → ℝ} {r u : ℝ} {C : J → Cell}

theorem Cell.Tests.slice (h : j.Tests f r u) (n : ℕ) :
    (j.slice n).Tests f r u := by
  refine ⟨⟨j.slice_good h.reg.good n,h.reg.ca,h.reg.cb,h.reg.cd⟩, h.pos,h.rate,h.output,h.active,?_⟩
  intro a b ht
  apply h.mixed
  have hp := (j.slice n).hpos (j.slice_good h.reg.good n)
  change (if j.A a then (j.slice n).h else -(j.slice n).h) +
    (if j.B b then (j.slice n).h else -(j.slice n).h) = 0 at ht
  unfold Cell.u Cell.v
  by_cases ha : j.A a <;> by_cases hb : j.B b <;>
    simp only [ha,hb,if_false,if_true] at ht ⊢ <;> linarith

def GoodGrid (C : J → Cell) (f : S5 → ℝ) (r : ℝ) := ∀ j, ∃ u, (C j).Tests f r u

theorem GoodGrid.sum {D : I → Cell} (h : GoodGrid C f r) (d : GoodGrid D f r) :
    GoodGrid (Sum.elim C D) f r := by
  rintro (j|i)
  · exact h j
  · exact d i

theorem GoodGrid.split_grid (h : GoodGrid C f r) (i : J) (n : ℕ) :
    GoodGrid (split C i n) f r := by
  rintro (j|j)
  · obtain ⟨u,hu⟩ := h j
    simp only [split,Sum.elim_inl]
    split_ifs
    · exact ⟨u,hu.slice n⟩
    · exact ⟨u,hu⟩
  · obtain ⟨u,hu⟩ := h i
    exact ⟨u,hu.slice n⟩

theorem GoodGrid.geometry [Fintype J] (h : GoodGrid C f r) (hf : realizes (network C) f)
    (hr : 0<r) : localGeometry r C := by
  choose u hu using h
  exact tested_geometry hu hf hr

theorem parity_tilt_grid (p : Bool) :
    GoodGrid (parityGrid (Real.log 49)) (tiltScore p) (rowRate κ₂) := by
  intro i
  exact ⟨2*κ₂, tests_sign i (Real.log_pos (by norm_num)) (by norm_num [κ₂])
    ((tilt_balance p).1.trans (by norm_num [κ₂])) (rate_algebra κ₂).1⟩

theorem geometry_one {t : ℝ} (hp : 0 < t) (ht : ∀ i,
    1-fiveTilt (pointSet i) (Real.exp t) / fiveTilt permutations (Real.exp t) = 10*κ₁) :
    localGeometry (rowRate κ₁) (cellsOne t) := by
  refine GoodGrid.geometry ?_ (circuit_one hp).scores (by unfold rowRate κ₁; positivity)
  apply GoodGrid.split_grid
  intro j
  exact ⟨10*κ₁,(profile_five j.1 (ht j.1)).tests (i:=j.2) (k:=t)
    (point_good (Function.Embedding.refl _) hp j) (by norm_num [κ₁]) (rate_algebra κ₁).2.1⟩

theorem geometry_two : localGeometry (rowRate κ₁) cellsTwo := by
  refine GoodGrid.geometry ?_ circuit_two.scores (by unfold rowRate κ₁; positivity)
  apply GoodGrid.split_grid
  apply GoodGrid.sum
  · intro j
    exact ⟨10*κ₁,(profile_four j.1).tests (i:=j.2) (k:=Real.log 2)
      (point_good firstFourEmbedding (Real.log_pos (by norm_num)) j)
      (by norm_num [κ₁]) (rate_algebra κ₁).2.1⟩
  · intro i
    exact ⟨2*κ₁,tests_sign i (Real.log_pos (by norm_num)) (by norm_num [κ₁])
      four_even (rate_algebra κ₁).1⟩

theorem geometry_three : localGeometry (rowRate κ₂) cellsThree := by
  refine GoodGrid.geometry ?_ circuit_three.scores (by unfold rowRate κ₂; positivity)
  apply GoodGrid.split_grid
  refine GoodGrid.sum ?_ (parity_tilt_grid false)
  intro i
  have ht (y : Fin 5) : ∃ a : S5, a • (0:Fin 5) = y := ⟨Equiv.swap 0 y,Equiv.swap_apply_left _ _⟩
  exact ⟨10*κ₂,profile_tilt_point.tests (k:=Real.log 36) (i:=i)
    (acted_good ht (Real.log_pos (by norm_num)) (by norm_num) (by norm_num) i)
    (by norm_num) (rate_algebra κ₂).2.1⟩

theorem geometry_four : localGeometry (rowRate κ₂) cellsFour := by
  refine GoodGrid.geometry ?_ circuit_four.scores (by unfold rowRate κ₂; positivity)
  apply GoodGrid.split_grid
  refine GoodGrid.sum ?_ (parity_tilt_grid true)
  intro i
  have ht (y : TwoSet) : ∃ a : S5, a • pair01 = y := by
    obtain ⟨s,_,hs⟩ := pair_trans y
    exact ⟨s,hs⟩
  exact ⟨30*κ₂,profile_tilt_pair.tests (k:=Real.log 21) (i:=i)
    (acted_good ht (Real.log_pos (by norm_num)) (by norm_num) (by norm_num) i)
    (by norm_num) (rate_algebra κ₂).2.2⟩

#print axioms geometry_one
#print axioms geometry_two
#print axioms geometry_three
#print axioms geometry_four
end
end MAIS.CosetSelection
