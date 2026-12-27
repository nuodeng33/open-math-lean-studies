module

public import RankCompetition.NR01.GaleMin
public import RankCompetition.NR01.OddFactors

/-!
A fixed linear objective exposes exactly one column ray on the normalized original slice, with no nondegeneracy assumption on its preimage.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice

variable {n : ℕ} (p : Pair n 9) (j : Fin n)

def activeCost : Fin 9 → ℝ := ∑ i ∈ active (Gon.column j), p.U i

theorem activeCost_mem : activeCost p j ∈ p.flip.space :=
  p.flip.space.sum_mem fun i _ => p.flip.H_mem i

theorem activeCost_apply (x : Fin 9 → ℝ) :
    weight (activeCost p j) x = ∑ i ∈ active (Gon.column j), p.image x i := by
  rw [dot_swap,activeCost,map_sum]
  exact sum_congr rfl fun i _ => dot_swap x (p.U i)

theorem activeCost_zero : weight (activeCost p j) (p.H j) = 0 := by
  rw [activeCost_apply,p.image_H]
  exact sum_eq_zero fun _ h => mem_active.mp h

theorem activeCost_zeroes {x : Fin 9 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hc : weight (activeCost p j) x ≤ 0) :
    ∀ i, Gon.column j i = 0 → p.image x i = 0 := by
  rw [activeCost_apply] at hc
  have hn (i) (_ : i ∈ active (Gon.column j)) := p.image_nn hx i
  have he := (sum_eq_zero_iff_of_nonneg hn).mp (le_antisymm hc (sum_nonneg hn))
  exact fun i hi => he i (mem_active.mpr hi)

variable [NeZero n]

theorem ray_eq (hn : 3 ≤ n) {x : Fin 9 → ℝ} (hv : x ∈ p.space)
    (hx : ∀ i, 0 ≤ x i) (hc : weight (activeCost p j) x ≤ 0) :
    p.image x = p.mass x • Gon.column j := by
  let t := 1-p.mass x
  let y := p.image x + t • Gon.column j
  have hy : y ∈ Gon.hull n := (Gon.hull n).add_mem (p.image_mem hv)
    ((Gon.hull n).smul_mem _ (Gon.column_mem _))
  have hm : Gon.mass n y = 1 := by
    unfold y
    rw [map_add,map_smul,Gon.mass_column hn,smul_eq_mul,mul_one]
    change p.mass x + (1-p.mass x) = 1
    ring
  have hp := Gon.exposed hn j hy hm (fun i hi => by
    simp [y,activeCost_zeroes p j hx hc i hi,hi])
  have he : y = Gon.column j := by
    funext i
    rw [Gon.coordinates hn hy,Gon.coordinates hn (Gon.column_mem j),hp,
      Gon.point_column hn,hm,Gon.mass_column hn]
  unfold y t at he
  rw [sub_smul,one_smul,← add_sub_assoc,add_comm] at he
  exact add_left_cancel (show Gon.column j + p.image x =
    Gon.column j + p.mass x • Gon.column j from sub_eq_iff_eq_add.mp he)

theorem activeCost_some (hn : 3 ≤ n) : ∃ k, 0 < weight (activeCost p j) (p.H k) := by
  have he : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨k,hk⟩ := exists_ne j
  refine ⟨k,lt_of_not_ge fun h => hk (Gon.root_inj n ?_)⟩
  have hq := ray_eq p j hn (p.H_mem k) (p.h_nn k) h
  rw [p.mass_H hn,one_smul,p.image_H] at hq
  rw [← Gon.point_column hn k,hq,Gon.point_column hn]

end RankCompetition.NR01.Gale.Flag
