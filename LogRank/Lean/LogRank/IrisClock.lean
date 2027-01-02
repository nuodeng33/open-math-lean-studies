module

public import LogRank.IrisWindow
public import LogRank.IrisSelectionAxis
public import LogRank.AxisFlowInterface

/-! Both clocks use the same physical time with two different arrival labelings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
open Real
variable {Z L H : Type} [Fintype Z] [Fintype L] [Fintype H]
    {d N j : ℕ} {u g : Coef Z d}
    {A : Matrix (Key Z d) L ℝ} {B : Matrix (Key Z d) H ℝ}
    {P Q₀ : Op Z d} {α r κ₀ κ₁ ε δ s : ℝ}

def schedule (A : Matrix (Key Z d) L ℝ) (B : Matrix (Key Z d) H ℝ)
    (κ₀ κ₁ : ℝ) (N : ℕ) : Axis Z d → ℕ :=
  Sum.elim (AxisFlow.clock A 1 κ₀ N) (AxisFlow.clock B 2 κ₁ N)

def weights (N : ℕ) (l : Axis Z d → ℕ) (t : ℝ) (i : Axis Z d) :=
  W (bandTime (N+1)) (l i) t

def tones (l : Axis Z d → ℕ) (t : ℝ) (i : Axis Z d) :=
  V (l i) t

omit [Fintype Z] in
theorem weights_ok (l : Axis Z d → ℕ) (hs : s ≤ bandTime (N+1)) (i : Axis Z d) :
    0 ≤ weights N l s i ∧ weights N l s i ≤ 1 :=
  ⟨(W_pos _ _ _).le,W_le_one _ hs⟩

omit [Fintype Z] in
theorem tones_ok (l : Axis Z d → ℕ) (s : ℝ) (i : Axis Z d) :
    1/2 ≤ tones l s i ∧ tones l s i ≤ 1 :=
  ⟨V_lower _ _,V_le_one _ _⟩

theorem clock_score (hA : Shrink A (AxisFlow.ridge 1 κ₀ s) P)
    (hB : Shrink B (AxisFlow.ridge 2 κ₁ s) Q₀)
    (h₀ : 0 < κ₀) (h₁ : 0 < κ₁) (hm : κ₀^2 * Angle.mass A ≤ 1)
    (hn : κ₁^2 * Angle.mass B ≤ 1) (hg : g (Jet.empty Z d) = 0)
    (hr : r^2 = d*α^2) (ha : 1 ≤ α) (N : ℕ) (ε : ℝ) :
    let l := schedule A B κ₀ κ₁ N
    Mica.score d ε (Mica.physicalPacket r g) (P + Q₀) ≤
      ε + ∑ i ∈ range (N+2), (d*(2^16 * exp (-2 * max (bandTime i - s) 0))) *
        (4^d*(2^(15*d)*sqMean d (field g r (AxisFlow.axes A) (AxisFlow.axes B)
          (weights N l (bandTime i)) (tones l (bandTime i))))) := by
  intro l
  have he : P + Q₀ = axes (fromCols (AxisFlow.axes A) (AxisFlow.axes B))
      (Sum.elim (AxisFlow.j A 1 κ₀ s) (AxisFlow.j B 2 κ₁ s)) := by
    rw [axes_both,AxisFlow.shrink_diagonal hA,AxisFlow.shrink_diagonal hB]
    rfl
  rw [he]
  refine physical_prefix hg (AxisFlow.axes_right_of A) (AxisFlow.axes_right_of B) hr ha
    (by norm_num : (1:ℝ) ≤ 4) l (fun i => weights N l (bandTime i))
    (fun i => tones l (bandTime i)) (fun i => 2^16 * exp (-2 * max (bandTime i-s) 0))
    ?_ ?_ ?_ ?_ (fun _ _ => by positivity) ?_ (fun i _ => tones_ok l _) ε
  · rintro (k|k) <;> exact Nat.lt_succ_of_le (AxisFlow.clock_bound _ _ _ _ _)
  · rintro (k|k) <;> exact AxisFlow.j_nonneg _ _ _ _ _
  · rintro i _ (k|k) hi <;> exact AxisFlow.at_prefix _ _ _ _ _ _ _ hi
  · rintro (k|k)
    · exact AxisFlow.arriving (Or.inl rfl) h₀ hm N s k
    exact AxisFlow.arriving (Or.inr rfl) h₁ hn N s k
  intro i hi
  exact weights_ok l (bandTime_mono (by omega))

end LogRank.Iris
