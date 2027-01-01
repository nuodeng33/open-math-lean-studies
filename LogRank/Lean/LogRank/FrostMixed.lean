module

public import LogRank.FrostMixedRaw
public import LogRank.FrostMixedSym

/-! Each test uses at least the prescribed number of hits minus the exceptional slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression

variable {H L Z : Type} {g : ℕ}

variable [Fintype H] [Fintype L] [Fintype Z] {x y : H → ℝ} {w : L → ℝ}
    {Q : Matrix Z (H × L) ℝ} {μ : ℝ}

private theorem sym_test (hQ : Contractive Q) (hx : en x ≤ 1) (hy : en y ≤ 1)
    (hw : en w = 1) (hu : en (Q *ᵥ Compression.pair x w) ≤ μ) (hμ : μ ≤ 1)
    {S : Finset (Fin g)} {p : ℕ} (hp : p ≤ S.card) (T : Finset (Fin g)) :
    Match.mass (fun u => Match.sym (Match.rawTest Q S u) ⬝ᵥ mixed x y w T) ≤
      μ^(p-T.card) := by
  let P := fun σ : Equiv.Perm (Fin g) => mixed x y w (T.map σ.toEmbedding)
  have hs : Match.sym (mixed x y w T) = fun z => Match.av (fun σ => P σ z) :=
    funext (Mix.sym_eval x y w T)
  simp_rw [Match.sym_pair,hs,Mix.inner_av _ P]
  apply Mix.av_mass (fun σ u => Match.rawTest Q S u ⬝ᵥ P σ)
  intro σ
  simpa only [card_map] using Mix.raw hQ hx hy hw hu hμ hp (T.map σ.toEmbedding)

theorem mix_test (hQ : Contractive Q) (hx : en x ≤ 1) (hy : en y ≤ 1)
    (hw : en w = 1) (hu : en (Q *ᵥ Compression.pair x w) ≤ μ) (hμ : μ ≤ 1)
    (I : Finset (Fin g)) (p : ℕ) (T : Finset (Fin g)) :
    en (Match.detector Q I p *ᵥ mixed x y w T) ≤
      (2:ℝ)^I.card * μ^(p-T.card) := by
  have hd : Match.detector Q I p *ᵥ mixed x y w T =
      fun a => if a.1 ∈ Match.tests I p then
        Match.sym (Match.rawTest Q a.1 a.2) ⬝ᵥ mixed x y w T else 0 := by
    funext ⟨S,u⟩
    by_cases hs : S ∈ Match.tests I p
    · have he : Match.detector Q I p (S,u) = Match.sym (Match.rawTest Q S u) := by
        funext z
        simp [Match.detector,hs]
      rw [ite_eq_left hs]
      exact congrArg (fun v => v ⬝ᵥ mixed x y w T) he
    simp [mulVec,dotProduct,Match.detector,hs]
  change Match.mass _ ≤ _
  rw [hd,Match.mass_slices (Match.tests I p) (fun S u =>
    Match.sym (Match.rawTest Q S u) ⬝ᵥ mixed x y w T)]
  refine Match.sum_tests_le (pow_nonneg ((en_nn _).trans hu) _) I p _ fun S hs => ?_
  exact sym_test hQ hx hy hw hu hμ (Match.tests_mem.mp hs).2 T

end LogRank.Frost
