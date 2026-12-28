module

public import CostWindows.Middle

@[expose] public section
namespace MultiplicationBudget.CostWindows
open ReverseBounds StableProfiles CostFlatness CostTransport Finset MeasureTheory Filter
noncomputable section

open scoped Classical

def target (θ : ℝ) := Set.Ioo (2-θ) (2-θ/2)
def candidates (s : Finset ℕ) (c : ℕ → ℝ) (K θ : ℝ) :=
  s.filter fun i => c i/K ∈ target θ

variable {P : Sample} {A : Set ℝ} {K θ : ℝ}

lemma target_mass (pos : 0 < θ) (le : θ ≤ 2) :
    volume.real (target θ ∩ Set.Icc 0 2)/2 = θ/4 := by
  have sub : target θ ⊆ Set.Icc 0 2 := fun x hx =>
    ⟨by linarith only [hx.1,le],by linarith only [hx.2,pos]⟩
  rw [Set.inter_eq_left.mpr sub,target,Real.volume_real_Ioo,max_eq_left (by linarith)]
  ring

lemma interval_test (h : Test P A K) (pos : 0 < θ) (le : θ ≤ 2) :
    |((candidates P.s P.c K θ).card:ℝ)/P.N-θ/4| ≤ 226*(sigma P A K)^(1/4:ℝ) := by
  have conn : (target θ).OrdConnected := Set.ordConnected_Ioo
  have bound := CostTransport.interval h conn
  rwa [target_mass pos le] at bound

def margin (θ : ℝ) := (θ/3616)^4

lemma margin_small (pos : 0 < θ) (le : θ ≤ 2) : margin θ ≤ 1 :=
  pow_le_one₀ (by positivity) (by linarith only [le])

lemma margin_cost (pos : 0 < θ) (nn : 0 ≤ sigma P A K) (h : sigma P A K ≤ margin θ) :
    226*(sigma P A K)^(1/4:ℝ) ≤ θ/16 := by
  have le := Real.rpow_le_rpow nn h (by norm_num : (0:ℝ) ≤ 1/4)
  rw [margin,←Real.rpow_natCast_mul (by positivity : 0 ≤ θ/3616)] at le
  norm_num at le
  linarith only [le]

lemma abundance (h : Supports P P.s A) (one : 1 ≤ K) (many : P.s.Nonempty)
    (pos : 0 < θ) (le : θ ≤ 2) (fit : amount P P.s A K ≤ margin θ*(P.N*K)) :
    3*θ*P.N ≤ 16*((candidates P.s P.c K θ).card:ℝ) := by
  have p : 0 < P.N*K := mul_pos (Nat.cast_pos.mpr (card_pos.mpr many))
    (zero_lt_one.trans_le one)
  have test := h.test K one many (fit.trans (mul_le_of_le_one_left p.le (margin_small pos le)))
  have frac : sigma P A K ≤ margin θ := by
    rwa [sigma,expanded h,div_le_iff₀ p]
  have bound := (abs_le.mp ((interval_test test pos le).trans (margin_cost pos test.pos.le frac))).1
  have lower : 3*θ/16 ≤ ((candidates P.s P.c K θ).card:ℝ)/P.N := by linarith only [bound]
  linarith only [(le_div_iff₀ test.n_pos).mp lower]

end
end MultiplicationBudget.CostWindows
