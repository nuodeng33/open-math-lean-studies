import GramTest
import WindowCore

open Polynomial TraceCost
open Matrix (trace)
open scoped Classical
noncomputable section
namespace BoundaryGram

open LogRank LogRank.Jet LogRank.Compression Matrix Finset LetterCost

variable {X Z : Type} [Fintype X] [Fintype Z] {k d n : ℕ} {a b C : ℝ}

/-- Aggregate for a single weight vector.  The argument j is zero-based. -/
def moment (z : X → Z → ℝ) (c : X → ℝ) (θ : ℝ) (j : ℕ) :=
  ∑ i, ∑ l, c i*c l*reading j (z i) (z l) θ

def supported (z : X → Z → ℝ) (θ : ℝ) (S : Finset ℝ) :=
  ∀ i l, θ + z i ⬝ᵥ z l ≠ 0 → θ + z i ⬝ᵥ z l ∈ S

theorem sum_modes (z : X → Z → ℝ) (c : X → ℝ) (θ : ℝ) {S : Finset ℝ}
    (hs : supported z θ S) : ∃ w : ℝ → ℝ, ∀ j,
    moment z c θ j = ∑ u ∈ S, w u * u^(j+1) := by
  refine ⟨fun u => ∑ i, ∑ l, if θ + z i ⬝ᵥ z l = u then c i*c l else 0,?_⟩
  intro j
  simp only [moment,reading_eq,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm (s := S)]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := S)]
  apply sum_congr rfl
  intro l _
  rw [Finset.sum_ite_eq]
  by_cases he : θ + z i ⬝ᵥ z l = 0
  · simp [he]
  · rw [ite_eq_left (hs i l he)]

/-- Actual boundary moments may hide some frequencies. A window on a
known common support suffices even if the feature dimensions differ. -/
theorem restore {Y W : Type} [Fintype Y] [Fintype W]
    {z : X → Z → ℝ} {c : X → ℝ} {θ : ℝ} {v : Y → W → ℝ} {e : Y → ℝ} {η : ℝ}
    {S : Finset ℝ} (h0 : 0 ∉ S) (hz : supported z θ S) (hv : supported v η S)
    (j : ℕ) (he : ∀ t < S.card, moment z c θ (j+t) = moment v e η (j+t)) :
    ∀ i, moment z c θ i = moment v e η i := by
  obtain ⟨p,hp⟩ := sum_modes z c θ hz
  obtain ⟨r,hr⟩ := sum_modes v e η hv
  have hh := OrderWindow.recover S h0 p r (j+1) (by
    intro t ht
    rw [show j+1+t=j+t+1 by omega,← hp,← hr,he t ht])
  intro i
  rw [hp,hr]
  exact Finset.sum_congr rfl fun x hx => by rw [hh x hx]

theorem score_restore {Y W : Type} [Fintype Y] [Fintype W]
    {z : X → Z → ℝ} {c : X → ℝ} {v : Y → W → ℝ} {e : Y → ℝ}
    {S : Finset ℝ} (h0 : 0 ∉ S) (hz : supported z 0 S) (hv : supported v 0 S)
    (j : ℕ) (he : ∀ t < S.card, moment z c 0 (j+t) = moment v e 0 (j+t))
    (r : ℝ) (n : ℕ) : score z c r n = score v e r n := by
  change (∑ i ∈ range n, (r^(i+1))^2 * moment z c 0 i) =
          ∑ i ∈ range n, (r^(i+1))^2 * moment v e 0 i
  exact sum_congr rfl fun i _ => by rw [restore h0 hz hv j he]

theorem zero_moment (z : X → Z → ℝ) (c : X → ℝ) (j : ℕ) :
    moment z c 0 j = layer z c (j+1) := by
  simp only [moment,layer,reading_eq,zero_add]

theorem one_moment (z : X → Z → ℝ) (c : X → ℝ) (j : ℕ) :
    moment z c 1 j = layer (fun i => left (z i)) c (j+1) := by
  simp only [moment,layer,reading_eq,dot]

/-- Adding a common coordinate of size one forces the normalized
aggregate to be monotone at every order. -/
theorem monotone_one (z : X → Z → ℝ) (c : X → ℝ) :
    Monotone (moment z c 1) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [one_moment,one_moment,LetterCost.next _ _ (i+1)]
  have h := single_le_sum (f := fun l : I Z =>
    layer (fun a => left (z a)) (fun a => c a*(left (z a) l)) (i+1))
    (fun _ _ => positive _ _ _) (mem_univ (Sum.inl none))
  simpa only [left,Sum.elim_inl,vec,mul_one] using h

end BoundaryGram
end
