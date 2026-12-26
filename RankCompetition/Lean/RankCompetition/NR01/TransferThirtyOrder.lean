module

public import RankCompetition.NR01.TransferThirtyGate

/-! Two moves using a common label cannot interlace in
the cyclic ordering. Two consecutive opposite rows give
a direct proof using alternation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

open RankCompetition.NR01.Transfer

variable {F : System} {u v : Site} {k : Label}

lemma System.nonneg (F : System) (i : Site) : 0 ≤ value i := by
  rw [← add_zero i,← F.matrix]
  exact sum_nonneg fun _ _ => mul_nonneg (F.X.nn _ _) (F.Y.nn _ _)

lemma System.positive (F : System) (i : Site) (hi : 2 ≤ i.val) : 0 < value i :=
  (F.nonneg i).lt_of_ne (Ne.symm fun h => by
    have ht := (zeros i).mp h
    simp only [Fin.ext_iff] at ht
    omega)

lemma Block.ordered (P : Block F) (hi : 1 ∈ P.C) (hj : 2 ∈ P.C)
    (hu : F.X.Step 1 u k) (hv : F.X.Step 2 v k) (hl : 2 < u.val) (hr : u.val < v.val) : False := by
  have hy : 29 ∈ P.D := P.sparse hi (Or.inl (by decide))
  let f := fun i => value (u+29)*value (i+0) + (-value u)*value (i+29)
  have hw : AffineWave f := value_combo _ _ _ _
  have ha : f 1 = 0 := by
    unfold f
    rw [(zeros (1+0)).mpr (.inr (by decide)),(zeros (1+29)).mpr (.inl (by decide))]
    ring
  have hb : 0 < f 2 := by
    unfold f
    rw [(zeros (2+29)).mpr (.inr (by decide)),mul_zero,add_zero]
    exact mul_pos (F.positive _ (by rw [Fin.val_add,show (29:Site).val = 29 by rfl];omega))
      (F.positive _ (by decide))
  have hc : f u = 0 := by unfold f;rw [add_zero];ring
  have hd : 0 ≤ f v := by
    have huh := P.along hi hy hu
    have hvh := P.along hj hy hv
    have hu₀ := P.along hi P.pair.1 hu
    have hv₀ := P.along hj P.pair.1 hv
    rw [(zeros (1+29)).mpr (.inl (by decide)),mul_zero,zero_add] at huh
    rw [(zeros (2+29)).mpr (.inr (by decide)),mul_zero,zero_add] at hvh
    rw [add_zero,add_zero,(zeros 1).mpr (.inr rfl),mul_zero,zero_add] at hu₀
    unfold f
    rw [huh,hvh,hu₀,hv₀]
    have he : 0 ≤ P.factor 2 v := div_nonneg (F.X.nn _ _) (F.X.nn _ _)
    have hg := mul_nonneg (mul_nonneg (F.X.nn u k) (F.Y.nn 29 k))
      (mul_nonneg he (F.nonneg (2+0)))
    linear_combination hg
  exact hb.ne' ((hw.no_alternate (by decide) (by decide : (1:Site)<2)
    (show (2:Site) < u from hl) hr ha.le hb.le hc.le hd) _)

end RankCompetition.NR01.Odd.Thirty
