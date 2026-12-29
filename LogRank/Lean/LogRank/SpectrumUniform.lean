module

public import LogRank.SpectrumPlenty

/-! On every sufficiently large restriction, an arbitrary-rank matrix close in mean square has many substantial minors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spectrum

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Volume Angle Real Erasure
variable {s j a z : ℕ} {B' L δ : ℝ} {f : X → Y → Bool}

variable [Fintype X] [Fintype Y] {S A' : Finset X} {T D : Finset Y}

def Barrier (f : X → Y → Bool) (s c : ℕ) :=
  ∀ L : ℝ, 1 ≤ 2*L → ⌊Volume.charge s L⌋₊+2 ≤ c →
    areaRoot X Y*L < nuclear (Paths.signed f) ∧
    ∀ (M : Matrix X Y ℝ) (δ B : ℝ),
      √(mass (Paths.signed f-M)) ≤ areaRoot X Y*δ → 0 ≤ B →
      8*B*height (s+1)+√(s+1:ℕ)*δ ≤ L →
      High M (s+1) B ∧
      (∃ k : ℕ, 0 < k ∧ k ≤ s+1 ∧
        ∃ (x : Fin k ↪ X) (y : Fin k ↪ Y), B^k < |(M.submatrix x y).det|) ∧
      ((∀ i j, |M i j| ≤ 1) → Plenty M (s+1) (B/2))

theorem barrier (hc : Core f s c S T) (hs : A' ⊆ S) (ht : D ⊆ T)
    (hx : S.card ≤ 2^q*A'.card) (hy : T.card ≤ 2^q*D.card) :
    Barrier (block f A' D) s (c-q) := by
  intro L hL hz
  have ht' : q+(⌊Volume.charge s L⌋₊+2) ≤ c := by omega
  refine ⟨lower_trace hc hs ht hx hy hL ht',?_⟩
  intro M δ B he hb hl
  have hh := escape hc hs ht hx hy hL ht' M he hb hl
  refine ⟨hh,hh.actual hb,fun hm => frequency hm (by positivity) ?_⟩
  rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

end LogRank.Spectrum
