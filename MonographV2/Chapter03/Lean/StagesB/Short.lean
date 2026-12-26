module

public import StagesB.Compressed

/-! The actual quartic pushforward identity in the two-direction algebra. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial OrderedB AffineB
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 48000

variable {R : Type} [CommRing R] (x : Labels R)

lemma compressed_C : jet (octic (weighted x)) = draw (oct4 x) := by
  simp only [octic,lin4,lin2,map_add,map_mul,lifted,jet_X,constant_embed,
    atom_zero x 0 rfl,atom_zero x 1 rfl,atom_one x 13 rfl,atom_one x 14 rfl,
    atom_two x 21 rfl,atom_two x 22 rfl,atom_three x 29 rfl,scalar,oct4,draw_quad]
  apply quad_ext <;> simp <;> ring

lemma compressed_D : jet (twelfth (weighted x)) = draw (twelve4 x) := by
  rw [twelfth,seventh_tag]
  simp only [lin4,lin2,map_add,map_mul,lifted,jet_X,constant_embed,tag_three,
    atom_zero x 2 rfl,atom_zero x 3 rfl,atom_zero x 4 rfl,atom_one x 15 rfl,
    atom_one x 16 rfl,atom_one x 17 rfl,atom_two x 23 rfl,atom_two x 24 rfl,
    atom_two x 25 rfl,atom_three x 30 rfl,scalar,twelve4,draw_quad]
  apply quad_ext <;> simp <;> ring

theorem compressed_F : jet (F (weighted x)) = draw (short x) := by
  have hu : jet (adj (weighted x)) = draw (u4 x) :=
    compressed_low x 6 7 18 26 rfl rfl rfl rfl
  have hv : jet (term (weighted x)) = draw (v4 x) :=
    compressed_low x 8 9 19 27 rfl rfl rfl rfl
  have hr : jet (AffineB.residual (weighted x)) = draw (r4 x) :=
    compressed_low x 11 12 20 28 rfl rfl rfl rfl
  simp only [F,short,map_add,map_mul,compressed_C,compressed_D,hu,hv,hr,scalar_draw,
    atom_zero x 5 rfl,atom_zero x 10 rfl]

theorem compressed (j : Fin 31) :
    H x j = (atIndex (j.val%4) (short x)).coeff (j.val/4) := by
  rw [mixed,rawTwo,←read_jet,compressed_F,coeff_draw]

end
end MultiplicationBudget.StagesB
