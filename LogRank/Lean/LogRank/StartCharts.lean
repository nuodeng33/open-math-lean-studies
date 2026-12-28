module

public import LogRank.PlaceCoefficients

/-! Start with a bounded sign factorization obtained from the actual bit rank. -/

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


variable {g : X → Y → Bool}

theorem first_rep {v : Y → Z → ℝ} (hb : 2 ≤ b)
    (hv : ∀ y, en (v y) ≤ (r:ℝ)+1) (he : ∀ x y, z x ⬝ᵥ v y = Paths.signed g x y)
    (hr : r ≤ b^m) (x : X) (y : Y) :
    Represents g (fun i => (√((r:ℝ)+1))⁻¹ • z i) b (m+1+10) 1 x y := by
  let a := √((r:ℝ)+1)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hsq : a^2 = (r:ℝ)+1 := Real.sq_sqrt (by positivity)
  refine ⟨place (letter Z) (a • v y),place_out _ _ (no_letter Z),?_,?_⟩
  · rw [en_place,Square.en_factor,hsq]
    apply le_trans _ (start_price hr hb)
    have hs := mul_le_mul_of_nonneg_left (hv y) (by positivity : 0 ≤ (r:ℝ)+1)
    nlinarith only [hs,sq_nonneg ((r:ℝ)+1)]
  intro i
  rw [read_letters,← smul_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  change a⁻¹ * (a * _) = _
  rw [inv_mul_cancel_left₀ ha.ne',sub_dotProduct,he,he]

theorem first_radius {u : Z → ℝ} (hb : 2 ≤ b) (hu : en u ≤ (r:ℝ)+1) :
    Radius b 1 (en ((√((r:ℝ)+1))⁻¹ • u)) := by
  have h : en ((√((r:ℝ)+1))⁻¹ • u) ≤ 1 := by
    rwa [Square.en_factor,inv_pow,Real.sq_sqrt (by positivity),
      inv_mul_le_iff₀ (by positivity),mul_one]
  exact (pow_le_pow_left₀ (en_nn _) h 1).trans (radius_base hb)

variable [Fintype X] [Fintype Y] [Nonempty Y]

theorem first_chart (hb : 2 ≤ b) (hr : (bitMatrix g).rank ≤ b^m) :
    ∃ z : X → Fin (Paths.signed g).rank → ℝ,
      encodes g z (fun _ => univ) b (m+1+10) 1 (m+1) := by
  obtain ⟨z,v,hz,hv,he⟩ := Angle.bit_chart g
  refine ⟨fun i => (√(((bitMatrix g).rank:ℝ)+1))⁻¹ • z i,?_,fun _ => univ_nonempty,
    fun i => first_radius hb (hz i),fun i y _ => first_rep hb hv he hr i y⟩
  rw [Fintype.card_fin]
  exact (Paths.signed_rank g).trans (initial_size hr hb)

theorem finish_charts (hb : 2 ≤ b) (hr : (bitMatrix g).rank ≤ b^m)
    (ha : Allow (m+1) 1 (m+1) b) :
    ∃ (V : Type) (_inst : Fintype V) (u : X → V → ℝ) (U : X → Finset Y),
      Counts b (work (m+1) 1) (fun _ => univ) U ∧
      encodes g u U b 10 (lastLength (m+1) 1) (liftedSize (m+1) 1 (m+1)) := by
  obtain ⟨z,hz⟩ := first_chart hb hr
  exact iterate ha (by decide) hz

end LogRank.Rounds
