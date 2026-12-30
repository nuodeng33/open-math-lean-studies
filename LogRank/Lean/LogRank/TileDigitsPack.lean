module

public import LogRank.TileDigitsLift

/-! A packing holds at every center with the same number of points.
After the low digit is chosen, the high digits may depend on its lift. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset
open scoped Classical

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup G] {L : Submodule ℤ E} {b c d t : ℝ}

/-- A family with at least exp(b) points for every translated squared
norm budget. The index type does not depend on the offset. -/
def DigitPacking (L : Submodule ℤ E) (b c : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Real.exp b ≤ (Fintype.card I : ℝ) ∧
    ∀ w : E, ∃ f : I ↪ L, ∀ i, ‖w + (f i : E)‖^2 ≤ ‖w‖^2 + c

omit [InnerProductSpace ℝ E] in
theorem DigitPacking.zero (L : Submodule ℤ E) : DigitPacking L 0 0 := by
  refine ⟨Unit,inferInstance,by simp,?_⟩
  intro w
  refine ⟨⟨fun _ => 0,fun _ _ _ => Subsingleton.elim _ _⟩,?_⟩
  intro _
  change ‖w+((0 : L) : E)‖^2 ≤ ‖w‖^2+0
  simp

private theorem doubled (v : E) : ‖(2:ℝ) • v‖^2 = 4 * ‖v‖^2 := by
  rw [norm_smul,mul_pow]
  norm_num

private theorem translate_double (w v y : E)
    (hv : ‖w+v‖^2 ≤ ‖w‖^2 + t)
    (hy : ‖(2:ℝ)⁻¹ • (w+v)+y‖^2 ≤ ‖(2:ℝ)⁻¹ • (w+v)‖^2+c) :
    ‖w+(v+(y+y))‖^2 ≤ ‖w‖^2 + (4*c+t) := by
  let z := (2:ℝ)⁻¹ • (w+v)
  have hz : (2:ℝ) • z = w+v := smul_inv_smul₀ (by norm_num) _
  have he : 4*‖z‖^2 = ‖w+v‖^2 := by rw [← doubled,hz]
  rw [← add_assoc,← hz,← two_smul ℝ y,← smul_add,doubled]
  change ‖z+y‖^2 ≤ ‖z‖^2+c at hy
  linarith only [he,hv,hy]

private theorem double_cancel {u v : L} (he : u+u = v+v) : u = v := by
  apply Subtype.ext
  apply smul_right_injective E (by norm_num : (2:ℝ) ≠ 0)
  change (2:ℝ) • (u:E) = (2:ℝ) • (v:E)
  rw [two_smul,two_smul]
  exact congrArg (fun z : L => (z:E)) he

theorem DigitPacking.append (h : DigitPacking L b c)
    (π : L →+ G) (hG : ∀ u : G, u+u=0)
    (B : Finset G) (hb : Real.exp d ≤ (B.card:ℝ))
    (hl : ∀ w : E, ∀ z : ↥B, ∃ v : L, π v = z.val ∧ ‖w+(v:E)‖^2 ≤ ‖w‖^2+t) :
    DigitPacking L (b+d) (4*c+t) := by
  obtain ⟨I,_,hi,hf⟩ := h
  refine ⟨I × ↥B,inferInstance,?_,?_⟩
  · rw [Real.exp_add,Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
    exact mul_le_mul hi hb (Real.exp_pos _).le (Nat.cast_nonneg _)
  intro w
  choose v hv ht using hl w
  choose f he using fun z => hf ((2:ℝ)⁻¹ • (w+(v z:E)))
  let g (x : I × ↥B) := v x.2 + (f x.2 x.1 + f x.2 x.1)
  have hg (i : I) (z : ↥B) : π (g (i,z)) = z.val := by
    unfold g
    rw [map_add,map_add,hG,add_zero,hv]
  have hinj : Function.Injective g := by
    rintro ⟨i,z⟩ ⟨j,u⟩ h'
    have hh : z = u := Subtype.ext ((hg i z).symm.trans ((congrArg π h').trans (hg j u)))
    subst u
    exact Prod.ext ((f z).injective (double_cancel (add_left_cancel h'))) rfl
  refine ⟨⟨g,hinj⟩,?_⟩
  rintro ⟨i,z⟩
  exact translate_double w (v z) (f z i) (ht z) (he z i)

end LogRank.Tile
