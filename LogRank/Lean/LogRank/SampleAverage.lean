module

public import LogRank.MixingCriterion

/-! Finite averages and the simultaneous contraction test in Luo §5.1. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Moment

open Finset Matrix Real
variable {I J Y : Type} [Fintype I] [Fintype J]
  {U V T : Finset Y} {K : ℝ} {w : Y → I → ℝ}

def avg (U : Finset Y) (g : Y → ℝ) : ℝ := (∑ i ∈ U, g i) / U.card

theorem card_real (h : U.Nonempty) : 0 < (U.card : ℝ) := by
  exact_mod_cast h.card_pos

theorem avg_times (h : U.Nonempty) (g : Y → ℝ) :
    (U.card : ℝ) * avg U g = ∑ i ∈ U, g i := by
  rw [avg,mul_div_cancel₀ _ (card_real h).ne']

theorem avg_const (h : U.Nonempty) (a : ℝ) : avg U (fun _ => a) = a := by
  rw [avg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (card_real h).ne']

theorem avg_mul (U : Finset Y) (a : ℝ) (g : Y → ℝ) :
    avg U (fun i => a * g i) = a * avg U g := by
  rw [avg,avg,← Finset.mul_sum,mul_div_assoc]

theorem avg_add (U : Finset Y) (g h : Y → ℝ) :
    avg U (fun i => g i + h i) = avg U g + avg U h := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_neg (U : Finset Y) (g : Y → ℝ) :
    avg U (fun i => -g i) = -avg U g := by
  rw [avg,avg,sum_neg_distrib,neg_div]

theorem avg_comm {Z : Type} (U : Finset Y) (V : Finset Z) (g : Y → Z → ℝ) :
    avg U (fun i => avg V (g i)) = avg V (fun j => avg U (fun i => g i j)) := by
  simp only [avg,← Finset.sum_div]
  rw [sum_comm]
  ring

theorem avg_sum {Z : Type} (U : Finset Y) (V : Finset Z) (g : Y → Z → ℝ) :
    avg U (fun i => ∑ j ∈ V, g i j) = ∑ j ∈ V, avg U (fun i => g i j) := by
  simp only [avg,← Finset.sum_div]
  rw [sum_comm]

theorem avg_congr {g h : Y → ℝ} (hh : ∀ i ∈ U, g i = h i) :
    avg U g = avg U h := by
  rw [avg,avg,sum_congr rfl hh]

theorem avg_mono {g h : Y → ℝ} (hh : ∀ i ∈ U, g i ≤ h i) :
    avg U g ≤ avg U h := by
  exact div_le_div_of_nonneg_right (sum_le_sum hh) (Nat.cast_nonneg _)

theorem avg_le {g : Y → ℝ} {a : ℝ} (hu : U.Nonempty) (hh : ∀ i ∈ U, g i ≤ a) :
    avg U g ≤ a :=
  (avg_mono hh).trans_eq (avg_const hu a)

theorem avg_nonneg {g : Y → ℝ} (hh : ∀ i ∈ U, 0 ≤ g i) : 0 ≤ avg U g :=
  div_nonneg (sum_nonneg hh) (Nat.cast_nonneg _)

theorem avg_zero_subset {g : Y → ℝ} (hu : U.Nonempty) (h : V ⊆ U)
    (hn : ∀ i, 0 ≤ g i) (hz : avg U g = 0) : avg V g = 0 := by
  have ht : ∑ i ∈ U, g i = 0 := by rw [← avg_times hu,hz,mul_zero]
  have hv : ∑ i ∈ V, g i = 0 :=
    le_antisymm ((sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hn i)).trans_eq ht)
      (sum_nonneg fun i _ => hn i)
  rw [avg,hv,zero_div]

def test (D : Matrix J I ℝ) (v : I → ℝ) : ℝ := (D *ᵥ v) ⬝ᵥ (D *ᵥ v)

def Contractive (D : Matrix J I ℝ) : Prop :=
  ∀ v : I → ℝ, test D v ≤ v ⬝ᵥ v

def paired (Q : Matrix J (I × I) ℝ) (w : Y → I → ℝ) (i j : Y) :=
  test Q (fun p => w i p.1 * w j p.2)

def Regular (K : ℝ) (w : Y → I → ℝ) (U : Finset Y) : Prop :=
  U.Nonempty ∧ ∀ {J : Type} [Fintype J] (D : Matrix J I ℝ), Contractive D →
    ∀ V ⊆ U, V.Nonempty →
      avg V (fun y => test D (w y)) ≤
        2 * avg U (fun y => test D (w y)) + 2 * (1 + log ((U.card : ℝ) / V.card)) / K

end LogRank.Moment
