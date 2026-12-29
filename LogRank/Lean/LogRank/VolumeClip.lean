module

public import LogRank.VolumeHalf

/-! A low average price on a single block gives an exact factorization on substantial subsets of both sides. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {C : ℝ}

theorem clip (M : Matrix X Y ℝ) (hp : 0 < C) (hm : nuclear M ≤ areaRoot X Y * C) :
    ∃ (U : Finset X) (V : Finset Y), Fintype.card X ≤ 2*U.card ∧
      Fintype.card Y ≤ 2*V.card ∧
      Blend.Price (M.submatrix (Subtype.val : U → X) (Subtype.val : V → Y)) (2*C) := by
  have hx : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hy : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  let w := areaRoot X Y * C
  have hw : 0 < w := by unfold w areaRoot;positivity
  obtain ⟨m,_,L,R,he,hl,hr⟩ := nuclear_factors M
  rw [Compression.mass_rows] at hl
  rw [Compression.mass_cols] at hr
  obtain ⟨U,hu,hL⟩ := half (z := fun i => Compression.en (L i))
    (fun _ => Compression.en_nn _) hw (hl.le.trans hm)
  obtain ⟨V,hv,hR⟩ := half (z := fun i => Compression.en (R.col i))
    (fun _ => Compression.en_nn _) hw (hr.trans hm)
  let a := √(2*w/Fintype.card X)
  have ha : 0 < a := by unfold a;positivity
  have hs : a^2 = 2*w/Fintype.card X := sq_sqrt (by positivity)
  refine ⟨U,V,hu,hv,Fin m,inferInstance,fun i => a⁻¹ • L i.val,fun j => a • R.col j.val,?_,?_,?_⟩
  · intro i
    rw [Square.en_factor,inv_pow,hs,inv_mul_le_iff₀ (by positivity),mul_one]
    exact hL _ i.property
  · intro j
    rw [Square.en_factor,hs]
    apply (mul_le_mul_of_nonneg_left (hR _ j.property) (by positivity)).trans
    have hw' : w^2 = Fintype.card X * (Fintype.card Y:ℝ)*C^2 := by
      unfold w
      rw [mul_pow,areaRoot,sq_sqrt (by positivity)]
    apply le_of_eq
    field_simp
    nlinarith only [hw']
  intro i j
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ ha.ne',
    Matrix.submatrix_apply,he]
  rfl

end LogRank.Volume
