module

public import LogRank.ExchangeSquared
public import LogRank.GapResult

/-! Upper estimates for position-dependent stage separations in every degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


/-- A separate stage separation is allowed at each site. -/
abbrev Schedule := (m : ℕ) → ℕ → Fin m → ℕ

def weight (l : A → ℕ) := ∑ a, (256:ℝ)⁻¹ ^ l a

def Admissible (g : Schedule) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ m n : ℕ,
    (n+1:ℝ) * weight (g m n) ≤ K * (m+n:ℝ)

/-- Arbitrary finite arrays at the prescribed costs. -/
def AllArrays (g : Schedule) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (m n : ℕ) {I J O : Type} [Fintype I] [Fintype J] [Fintype O]
    (C : Fin m → J → Matrix I O ℝ), (∀ a, Bounds (C a) (amp (g m n a))⁻¹) →
    ∀ p : Inputs (Fin m) (Fin n) J O → ℝ, SymInput p →
      energy C p ≤ K * (m+n:ℝ) * en p

/-- One common starting stage, one moment and one actual configuration for all sites. -/
def OnMoments (g : Schedule) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (m n i d : ℕ) {X Z : Type} [Fintype X] [Fintype Z]
    (z : X → Z → ℝ) (x : X) (v : Key Z d → ℝ), en v ≤ 1 → v ∈ positive z x →
    ∀ p : Inputs (Fin m) (Fin n) (Key Z d) (Key Z d) → ℝ, SymInput p →
      energy (fun a => Exchange.pair v i (g m n a)) p ≤ K * (m+n:ℝ) * en p

theorem weight_nn (l : A → ℕ) : 0 ≤ weight l :=
  sum_nonneg fun _ _ => by positivity

theorem load_eq (l : A → ℕ) :
    loadSq (fun a => (amp (l a))⁻¹) = weight l := by
  simp only [loadSq,weight,Gap.inv_amp]

theorem all_arrays {g : Schedule} (h : Admissible g) : AllArrays g := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨2+K,by positivity,?_⟩
  intro m n I J O _ _ _ C hc p hp
  apply (square_bound hc hp).trans
  rw [Fintype.card_fin,Fintype.card_fin,load_eq]
  apply mul_le_mul_of_nonneg_right _ (en_nn _)
  linarith only [h m n,weight_nn (g m n),Nat.cast_nonneg (α := ℝ) n]

theorem all_moments {g : Schedule} (h : AllArrays g) : OnMoments g := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨K,hk,?_⟩
  intro m n i d X Z _ _ z x v _ _ p hp
  exact h m n _ (fun _ => gap _ _ _) p hp

/-- Polynomial degree and alphabet size are unrestricted. -/
theorem filtered {B Z : Type} [DecidableEq A] [DecidableEq B] [Fintype Z] [Fintype B]
    {d : ℕ} (v : A → Key Z d → ℝ) (i l : A → ℕ)
    {p : Inputs A B (Key Z d) (Key Z d) → ℝ} (hp : SymInput p) :
    energy (fun a => Exchange.pair (v a) (i a) (l a)) p ≤
      (2*Fintype.card A + (Fintype.card B:ℝ)*(1+weight l)) * en p := by
  rw [← load_eq]
  exact square_bound (fun a => gap (v a) (i a) (l a)) hp

end LogRank.Bands
