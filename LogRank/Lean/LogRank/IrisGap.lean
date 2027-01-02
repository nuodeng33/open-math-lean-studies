module

public import LogRank.MicaPacket
public import LogRank.BrookReadBase

/-! One differing slot costs the positive covariance increment, regardless of ambient dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I : Type} [Fintype I] {d n : ℕ}
    {A B S : Matrix I I ℝ} {c b ε : ℝ}

open Mica

omit [Fintype I] in
theorem factor_gap (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : S.PosSemidef) (hc : 0 ≤ c) (hab : (B-A).PosSemidef)
    (hbs : (S-B).PosSemidef) (hgap : (c • S - (B-A)).PosSemidef) (n : ℕ) :
    (((n:ℝ)*c) • factor S n - (factor B n - factor A n)).PosSemidef := by
  have has : (S-A).PosSemidef := by simpa only [sub_add_sub_cancel] using hbs.add hab
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul,zero_smul,factor_nil,sub_self]
            exact PosSemidef.zero
  | succ n ih =>
    have hn := factor_pos hs n
    have he := (link_pos hgap hn).add (link_pos hab (factor_mono hb hs hbs n))
    have ht := (link_pos has (hn.smul (mul_nonneg (Nat.cast_nonneg n) hc))).add
      (link_pos ha ih)
    convert he.add ht using 1
    ext x y
    obtain ⟨u,rfl⟩ := (prependSlot I n).surjective y
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,factor_succ,
      link_entry,Nat.cast_add,Nat.cast_one]
    ring

theorem energy_gap (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : S.PosSemidef) (hc : 0 ≤ c) (hab : (B-A).PosSemidef)
    (hbs : (S-B).PosSemidef) (hgap : (c • S - (B-A)).PosSemidef)
    (x : Tape I n → ℝ) :
    energy B x - energy A x ≤ ((n:ℝ)*c) * energy S x := by
  have h := dot_nonneg (factor_gap ha hb hs hc hab hbs hgap n) x
  rwa [Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,sub_nonneg] at h

omit [Fintype I] in
theorem factor_scale (S : Matrix I I ℝ) (c : ℝ) (n : ℕ) :
    factor (c • S) n = c^n • factor S n := by
  ext i j
  simp [factor,prod_mul_distrib]

theorem energy_scale (S : Matrix I I ℝ) (c : ℝ) (x : Tape I n → ℝ) :
    energy (c • S) x = c^n * energy S x := by
  rw [energy,factor_scale,Matrix.smul_mulVec,dotProduct_smul]
  rfl

end LogRank.Iris
