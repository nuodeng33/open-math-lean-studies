import GramCombined
import RealRecover

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

open LogRank LogRank.Jet LogRank.Compression Matrix Finset LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d n : ℕ} {a b C : ℝ}

open LogRank.NilTest LogRank.Square LogRank.Grade

open OrderWindow

/-- The sampling set may depend on the known set of nonzero inner products.
The original list T of probe orders is independent of this set. -/
def Plan (D : Finset ℝ → Finset ℕ) : Prop :=
  ∀ S : Finset ℝ, 0 ∉ S → (D S).card = S.card ∧ (∀ k ∈ D S, 0 < k) ∧
    (Alternates (D S) ∨ ∀ x ∈ S, 0 < x)

def target (R : ℝ) (n : ℕ) (x : ℝ) :=
  ∑ t ∈ range n, (R^(t+1))^2 * x^(t+1)

/-- This interpolation system is independent of all row weights. -/
def rule (D : Finset ℝ → Finset ℕ) (S : Finset ℝ) (R : ℝ) (n : ℕ) :=
  if h : ∃ u : ℕ → ℝ, ∀ x ∈ S, (∑ k ∈ D S, u k * x^k) = target R n x
  then h.choose else 0

theorem rule_exact {D : Finset ℝ → Finset ℕ} (hD : Plan D)
    (S : Finset ℝ) (h0 : 0 ∉ S) (R : ℝ) (n : ℕ) :
    ∀ x ∈ S, (∑ k ∈ D S, rule D S R n k * x^k) = target R n x := by
  obtain ⟨hc,_,h⟩ := hD S h0
  have hh : Separates S (D S) :=
    h.elim (fun ht => alternating_separates h0 ht hc.le)
      (fun hp => positive_separates S _ hp hc.le)
  have hv := interpolate_set hc hh (target R n)
  rw [rule,dite_eq_left hv]
  exact hv.choose_spec

def fromSamples (D : Finset ℝ → Finset ℕ) (z : X → Z → ℝ) (c : X → ℝ) (R : ℝ) (n : ℕ) :=
  let S := entries z
  ∑ k ∈ D S, rule D S R n k * moment z c 0 (k-1)

theorem samples_exact {D : Finset ℝ → Finset ℕ} (hD : Plan D)
    (z : X → Z → ℝ) (c : X → ℝ) (R : ℝ) (n : ℕ) :
    fromSamples D z c R n = score z c R n := by
  let S := entries z
  obtain ⟨w,hw⟩ := sum_modes z c 0 (mem_entries z)
  have h0 : 0 ∉ S := notMem_erase _ _
  have hk := (hD S h0).2.1
  change (∑ k ∈ D S, rule D S R n k * moment z c 0 (k-1)) =
    ∑ t ∈ range n, (R^(t+1))^2 * moment z c 0 t
  trans ∑ x ∈ S, w x * target R n x
  · calc
      _ = ∑ k ∈ D S, ∑ x ∈ S, w x * (rule D S R n k * x^k) := by
        refine sum_congr rfl fun k hk' => ?_
        rw [hw,Nat.sub_add_cancel (hk k hk'),mul_sum]
        exact sum_congr rfl fun x _ => by ring
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        rw [← mul_sum,rule_exact hD S h0 R n x hx]
  unfold target
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [hw,mul_sum]
  exact sum_congr rfl fun x _ => by ring

/-- All hypotheses and the original probe table T are preserved. -/
def SamplePasses (D : Finset ℝ → Finset ℕ) (T : Finset ℕ) (k d : ℕ) (C : ℝ) : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] (z : X → Z → ℝ) (x : X) (f : X → Unit → Bool)
    (p : Key Z d → ℝ) (a L R ε : ℝ),
    0 < a → a ≤ ε → ε ≤ 1 → 2*(k:ℝ) ≤ L → (2*(k:ℝ)/L)^k ≤ ε → 1 ≤ R →
    ((d+d:ℕ):ℝ)+1 ≤ ε^2 * (R^(2*k+1))^2 →
    DegreeLE p k → p (empty Z d) = 0 → en p ≤ 1 →
    let u := damp Z d L *ᵥ p
    let q := quad (-a) u
    (∀ i, Jet.eval (z i - z x) ⬝ᵥ u =
      (a/2) * (Paths.signed f i () - Paths.signed f x ())) →
    (∀ i, Jet.eval (z i - z x) ⬝ᵥ q = 0) →
    (∀ t ∈ T, ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ pos (fun _ => 1) d z x) →
      en (Square.read H q t) ≤ ε^2*(1+Angle.mass H)) →
    ∀ c : X → ℝ,
      (∑ i, c i * ((a/2) * (Paths.signed f i () - Paths.signed f x ())))^4 ≤
        (C*ε) * (fromSamples D (fun i => z i - z x) c R (d+d))^2

theorem covers_samples {D : Finset ℝ → Finset ℕ} (hD : Plan D) {T : Finset ℕ} (hC : 0 ≤ C) :
    SamplePasses D T k d C ↔ CoversFits T k d C := by
  rw [← equivalent hC]
  unfold Passes SamplePasses
  simp only [samples_exact hD]


end BoundaryGram
end
