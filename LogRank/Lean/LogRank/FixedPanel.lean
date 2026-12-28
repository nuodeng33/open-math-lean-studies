module

public import LogRank.TwistExpansion

/-! A monochromatic rectangle gives a rank-one positive input
whose trace norm stays constant under the column sign channel. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


open scoped Classical in
def flag (U : Finset X) (x : X) : ℝ := if x ∈ U then 1 else 0

def unitFlag (V : Finset Y) (y : Y) := flag V y / √(V.card:ℝ)
def panel (U : Finset X) := vecMulVec (flag U) (flag U)

theorem panel_trace (U : Finset X) :
    (panel U).trace = (U.card:ℝ) := by
  classical
  simp [Matrix.trace,panel,diag_apply,vecMulVec_apply,flag]

theorem unitFlag_len {V : Finset Y} (hV : 0 < V.card) :
    ∑ y, (unitFlag V y)^2 = 1 := by
  classical
  simp only [unitFlag,div_pow,sq_sqrt (Nat.cast_nonneg _),← sum_div]
  rw [show ∑ y, flag V y ^ 2 = (V.card:ℝ) by
    simpa only [Matrix.trace,diag_apply,panel,vecMulVec_apply,sq] using panel_trace V]
  exact div_self (by positivity)

variable {U : Finset X} {V : Finset Y} {c : Bool}

omit [Fintype X] [Fintype Y] in
theorem panel_fixed (h : ∀ i ∈ U, ∀ y ∈ V, f i y = c) :
    twist f (unitFlag V) (panel U) = plainBlocks (unitFlag V) (panel U) := by
  classical
  ext i ⟨x,y⟩
  by_cases hi : i ∈ U
  · by_cases hx : x ∈ U
    · by_cases hy : y ∈ V
      · cases c <;> simp [twist,plainBlocks,Paths.signed,h i hi y hy,h x hx y hy]
      simp [twist,plainBlocks,unitFlag,flag,hy]
    simp [twist,plainBlocks,panel,vecMulVec_apply,flag,hx]
  simp [twist,plainBlocks,panel,vecMulVec_apply,flag,hi]

theorem panel_diffuse (hV : 0 < V.card)
    (ha : 2*(Fintype.card X * Fintype.card Y) ≤ 2^u * (U.card*V.card)) :
    Diffuse u (unitFlag V) (panel U) := by
  classical
  have hp : (0:ℝ) < V.card := by exact_mod_cast hV
  refine ⟨1 / V.card,by positivity,?_,?_⟩
  · intro x y
    rw [unitFlag,div_pow,sq_sqrt hp.le]
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ V <;>
      simp [panel,vecMulVec_apply,flag,hx,hy]
  rw [diagSum_psd (show (panel U).PosSemidef from outer _),panel_trace,← mul_div_assoc,mul_one,div_le_iff₀ hp,mul_assoc ((2:ℝ)^u)]
  exact_mod_cast ha

end LogRank.Angle
