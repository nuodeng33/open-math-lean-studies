module

public import RA18.SparseDecodeThree
public import RA18.ExcessInstances
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the same threshold, a small fixed menu recovers the price and fails as a local menu of successful choices. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Decoder
open Matrix Finset Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset ι} {U : Matrix ι (Fin r) ℝ}
    {f c : ι → ℝ}


open Filter Topology

/-- Price recovery and successful row selection have different quantifiers.
The same sets determine the prices at the fixed frame and miss nearby
targets of strictly lower total price. -/
theorem threshold {n : ℕ} {B : Frame n r} {d : Fin n → ℝ} (hm : Minimum B d)
    (hz : Excess.Zone r d) :
    ∃ (V : Frame n r) (T : Finset (Finset (Fin n))), Vᵀ * V = 1 ∧
      (∃ D : Frame r r, scaled B d = V * D) ∧
      T ⊆ tightSets B d ∧ T.card = n ∧ n < (tightSets B d).card ∧
      Best V T d ∧ price V T = d ∧ Boundary V d ∧ Excess.NearCompetition B d ∧
      ∀ O ∈ 𝓝 (B,d), ∃ u ∈ O, u ∈ Excess.Domain (Fin n) r (∑ i, d i) ∧
        ∀ S ∈ T, ¬ Wins u.1 u.2 S := by
  obtain ⟨V,T,hv,hD,hT,hc,hb,hp,ho⟩ := frame hm (by
    have h : (0:ℝ) < r := lt_of_le_of_lt (sum_nonneg (fun i _ => (hm.pos i).le)) hz.1
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp h))
  obtain ⟨he,hn⟩ := Excess.at_minimum hm hz
  rw [Fintype.card_fin] at he
  refine ⟨V,T,hv,hD,hT,hc,he,hb,hp,ho,hn,?_⟩
  intro O hO
  have hcard (S) (h : S ∈ T) : S.card = r := (mem_tight.mp (hT h)).1
  obtain ⟨u,hu,hf,hw,hl,hg⟩ := Excess.escape hm.full hm.pos hz hcard
    (fun S h => hm.lost S (hcard S h)) (by simpa using hc.le) hO
  exact ⟨u,hu,⟨hf,hw,hl⟩,hg⟩

theorem six_threshold :
    ∃ (B V : Frame 6 3) (T : Finset (Finset (Fin 6))),
      let d := price V T
      Vᵀ * V = 1 ∧ (∃ D : Frame 3 3, scaled B d = V * D) ∧
      T ⊆ tightSets B d ∧ T.card = 6 ∧
      Best V T d ∧ Boundary V d ∧ Minimum B d ∧ (∑ i, d i) ≤ 1 ∧
      ((∑ i, d i) = 1 ↔ ∀ n : ℕ, 3 < n → Claim n 3) ∧
      7 ≤ (tightSets B d).card ∧ Excess.NearCompetition B d := by
  obtain ⟨B,d,hm,ht,he,hc,hn⟩ := Excess.six_competition
  obtain ⟨V,T,hv,hD,hT,hs,hb,hp,ho⟩ := frame hm (by decide)
  refine ⟨B,V,T,?_⟩
  dsimp only
  rw [hp]
  exact ⟨hv,hD,hT,hs,hb,ho,hm,ht,he,hc,hn⟩

end RA18.Weight.Decoder
