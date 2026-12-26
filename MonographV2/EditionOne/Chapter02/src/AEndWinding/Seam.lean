module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Winding of a nonvanishing planar loop, using the actual covering-space
winding number, not a new abstract integer. The seam conditions below remain
explicit hypotheses; the analytic four-crossing-to-seam bridge is separate. -/
@[expose] public section
namespace MultiplicationBudget.AEndWinding
open unitInterval Set
noncomputable section

variable {p : ℝ} [Fact (0 < p)]

def loopWinding {x : AddCircle p} (γ : Path x x) : ℤ :=
  AddCircle.windingNumber (.of (.mk γ))

theorem lift_exists {x : AddCircle p} (γ : Path x x) :
    ∃ α : C(I, ℝ), ((↑) : ℝ → AddCircle p) ∘ α = γ := by
  let e : ℝ := (AddCircle.equivIco p 0 x : ℝ)
  have he : (e : AddCircle p) = x := AddCircle.coe_equivIco
  obtain ⟨α,hα,_⟩ := (AddCircle.isCoveringMap_coe p).exists_path_lifts γ.toContinuousMap e
    (γ.source.trans he.symm)
  exact ⟨α,hα⟩

theorem winding_eq_floor_jump {x : AddCircle p} (γ : Path x x)
    (α : C(I, ℝ)) (hα : ((↑) : ℝ → AddCircle p) ∘ α = γ) (cut : ℝ) :
    ⌊(α 1-cut)/p⌋ - ⌊(α 0-cut)/p⌋ = loopWinding γ := by
  have h : (loopWinding γ : ℝ) = (α 1-α 0)/p :=
    AddCircle.windingNumber_eq_div γ α hα
  have he : (α 1-cut)/p = (α 0-cut)/p + (loopWinding γ : ℝ) := by
    rw [h]
    ring
  rw [he,Int.floor_add_intCast]
  omega

/-- A real-valued normalized lift that does not meet any integer cannot
change bands on a connected interval. -/
theorem floor_const_of_avoids_integers (g : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (havoid : ∀ t ∈ Icc a b, ∀ k : ℤ, g t ≠ (k:ℝ)) :
    ⌊g a⌋ = ⌊g b⌋ := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · let k : ℤ := ⌊g a⌋+1
    have hlo : g a ≤ (k:ℝ) := by
      dsimp [k]
      push_cast
      exact (Int.lt_floor_add_one _).le
    have hki : k ≤ ⌊g b⌋ := by dsimp [k]; omega
    have hhi : (k:ℝ) ≤ g b := (by exact_mod_cast hki : (k:ℝ) ≤ (⌊g b⌋:ℝ)).trans (Int.floor_le _)
    obtain ⟨t,ht,he⟩ := (intermediate_value_Icc hab hg) ⟨hlo,hhi⟩
    exact havoid t ht k he
  · let k : ℤ := ⌊g b⌋+1
    have hlo : g b ≤ (k:ℝ) := by
      dsimp [k]
      push_cast
      exact (Int.lt_floor_add_one _).le
    have hki : k ≤ ⌊g a⌋ := by dsimp [k]; omega
    have hhi : (k:ℝ) ≤ g a := (by exact_mod_cast hki : (k:ℝ) ≤ (⌊g a⌋:ℝ)).trans (Int.floor_le _)
    obtain ⟨t,ht,he⟩ := (intermediate_value_Icc' hab hg) ⟨hlo,hhi⟩
    exact havoid t ht k he

def downCross (u v : ℝ) : Prop :=
  ∃ k : ℤ, (k:ℝ) < u ∧ u < (k:ℝ)+1 ∧ (k:ℝ)-1 < v ∧ v < (k:ℝ)

theorem downCross_floor {u v : ℝ} (h : downCross u v) : ⌊v⌋ = ⌊u⌋-1 := by
  obtain ⟨k,h₁,h₂,h₃,h₄⟩ := h
  have hu : ⌊u⌋=k := Int.floor_eq_iff.mpr ⟨h₁.le,h₂⟩
  have hv : ⌊v⌋=k-1 := Int.floor_eq_iff.mpr ⟨by push_cast; exact h₃.le,by push_cast; linarith⟩
  rw [hu,hv]

/-- For a loop with a continuous real lift, two seam-crossing arcs going
down one band each, separated by arcs avoiding the seam, yield exact winding
−2. The other axial crossings need not be seams. -/
theorem winding_two_down_arcs {x : AddCircle p} (γ : Path x x)
    (α : C(I, ℝ)) (hα : ((↑) : ℝ → AddCircle p) ∘ α = γ)
    (cut : ℝ) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0:ℝ) 1))
    (hαg : ∀ t : I, g t = (α t-cut)/p)
    (a b c d : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hd : d ≤ 1)
    (h₀ : ∀ t ∈ Icc (0:ℝ) a, ∀ k : ℤ, g t ≠ (k:ℝ))
    (h₁ : downCross (g a) (g b))
    (h₂ : ∀ t ∈ Icc b c, ∀ k : ℤ, g t ≠ (k:ℝ))
    (h₃ : downCross (g c) (g d))
    (h₄ : ∀ t ∈ Icc d (1:ℝ), ∀ k : ℤ, g t ≠ (k:ℝ)) :
    loopWinding γ = -2 := by
  have e₀ := floor_const_of_avoids_integers g ha (hg.mono (Icc_subset_Icc le_rfl
    (hab.trans hbc |>.trans hcd |>.trans hd))) h₀
  have e₁ := downCross_floor h₁
  have e₂ := floor_const_of_avoids_integers g hbc (hg.mono (Icc_subset_Icc
    (ha.trans hab) (hcd.trans hd))) h₂
  have e₃ := downCross_floor h₃
  have e₄ := floor_const_of_avoids_integers g hd (hg.mono (Icc_subset_Icc
    (ha.trans hab |>.trans hbc |>.trans hcd) le_rfl)) h₄
  have hw := winding_eq_floor_jump γ α hα cut
  have g₀ : g 0 = (α 0-cut)/p := hαg 0
  have g₁ : g 1 = (α 1-cut)/p := hαg 1
  rw [← g₀,← g₁] at hw
  omega

end
end MultiplicationBudget.AEndWinding
