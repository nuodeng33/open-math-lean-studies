module

public import RankCompetition.NR01.TransferThirtyRoot
public import RankCompetition.NR01.TransferAlternation

/-! Number both families in opposite circular directions.
The product for a pair of indices then depends only on
their sum, and vanishes at sums zero and one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

open RankCompetition.NR01.Transfer

def value (t : Site) := slack 30 0 t

lemma zeros (t : Site) : value t = 0 ↔ t = 0 ∨ t = 1 := by
  rw [value,zero_iff (by decide)]
  unfold incident
  simp only [show (0:Site).val = 0 by rfl,Fin.ext_iff,show (1:Site).val = 1 by rfl]
  omega

lemma value_add (x y : Site) : value (x+y) = Gon.G x (y-1) := by
  have he : x.val + (y-1).val + 1 = (x+y).val ∨
      x.val + (y-1).val + 1 = (x+y).val + 30 := by
    rw [Fin.val_add,Fin.val_sub]
    change x.val + (30-1+y.val)%30 + 1 = (x.val+y.val)%30 ∨
      x.val + (30-1+y.val)%30 + 1 = (x.val+y.val)%30+30
    omega
  unfold value slack entry Gon.G Gon.axis Gon.ray
  rw [show (0:Site).val = 0 by rfl]
  push_cast
  rw [← cos_neg ((1-2*((x+y).val:ℝ))*theta 30)]
  rcases he with h|h
  · have hf : (x.val:ℝ)+(y-1).val+1 = (x+y).val := by exact_mod_cast h
    rw [← hf]
    congr 2
    ring
  have hf : (x.val:ℝ)+(y-1).val+1 = (x+y).val+30 := by exact_mod_cast h
  have ht : 2*(x.val:ℝ)*theta 30 + theta 30 + 2*(↑(y-1).val:ℝ)*theta 30 =
      -((1-2*((x+y).val:ℝ))*theta 30) + 2*π := by
    linear_combination 2*theta 30*hf + 2*full_turn (by decide : 0 < 30)
  rw [ht,cos_add_two_pi]

lemma value_wave (x : Site) : AffineWave (fun t => value (t+x)) := by
  have he : (fun t => value (t+x)) = Gon.column (x-1) := funext fun t => value_add t x
  rw [he]
  exact wave_columns (Gon.column_mem _) (by decide)

lemma value_combo (x y : Site) (u v : ℝ) :
    AffineWave (fun t => u*value (t+x)+v*value (t+y)) := by
  obtain ⟨a,b,c,h⟩ := value_wave x
  obtain ⟨p,q,r,g⟩ := value_wave y
  refine ⟨u*a+v*p,u*b+v*q,u*c+v*r,fun t => ?_⟩
  dsimp only
  rw [show value (t+x) = _ from h t,show value (t+y) = _ from g t]
  ring

end RankCompetition.NR01.Odd.Thirty
