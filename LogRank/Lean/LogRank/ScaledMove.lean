module

public import LogRank.ProbeScaling

/-! A damped split has no exponential price in the ambient word length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}

open Square


variable [Fintype L]

theorem scale_move (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) (x : X)
    (P : Matrix (Key Z d) I ℝ)
    (H : Matrix (Key (W Z d) d) L ℝ)
    {D t' : ℝ} (hD : 1 ≤ D) (s : ℕ) (hs : (s:ℝ) ≤ D)
    (hc : Moment.Contractive H)
    (hpos : ∀ i, (damp (W Z d) d D * H).col i ∈ positive (widen ((2:ℝ) • z) R S) x)
    (hop : Moment.opLE (F (d := d) ((2:ℝ) • z) x *
      spun (B ((2:ℝ) • z) R S x * spread (damp Z d 2 * P))) t') :
    let G := damp (W Z d) d D * H
    let M := J Z d * spread (damp Z d 2 * P)
    Square.measure (damp Z d 2 * ((J Z d)ᵀ * G)) P (s+1) ≤
      2 * (Square.measure G (M - E (d := d) (widen ((2:ℝ) • z) R S) x * M) s +
        t'^2 * Angle.mass H) := by
  let z₂ := (2:ℝ) • z
  let G := damp (W Z d) d D * H
  let M := J Z d * spread (damp Z d 2 * P)
  obtain ⟨hG,hm,hp⟩ := restrict_probe z₂ R S x G (scale_contract _ hc hD) hpos
  dsimp only
  rw [scale_measure,measure_advance]
  rw [B,Matrix.mul_assoc] at hop
  apply (scale_transition z₂ x _ H (E (widen z₂ R S) x) M hG hc hp s hD hs hop).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hm.trans
      (adv_mass_left (damp_contractive _ _ hD) H)) (sq_nonneg t'))) (by norm_num)

def expand (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) :
    Recoding z (widen ((2:ℝ) • z) R S) d :=
  (Recoding.enlarge z d (by norm_num : (1:ℝ) ≤ 2)).chain
    (Recoding.single ((2:ℝ) • z) R S)

end LogRank.Rounds
