module

public import StructureCompetition.Marks45.Pivot
public import StructureCompetition.Marks45.Split

/-!
# The fourth physical gate and the following two inputs

NIL-PHYSICAL-44.md §1. All readout memberships are over the same
four-product space. The quartic multiplication table is the only
structural requirement on the pair t, U.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {t U : ℝ[X]} {A B D μ : ℝ} {w : Eleven} {z : Chart} {v : ℝ}

theorem Table.fourth_product (h : Table t U A B D μ) (hp : pivot w ≠ 0) :
    oneProduct (third t U w) (T t U w) := by
  obtain ⟨d,hd,he⟩ := h.invert hp (residualX w B μ) (residualY w A μ) (residualZ w A μ)
  let R := third t U w
  have ha : H t U w+d ∈ R := R.add_mem (new_mem _ _) (old_mem hd)
  have hb : J t U w ∈ R := old_mem (h.shift _ _)
  refine ⟨_,ha,_,hb,?_⟩
  have hm := R.sub_mem (h.residual w) he
  rw [sub_sub_sub_cancel_right,← sub_add_eq_sub_sub,← add_mul] at hm
  exact hm

theorem Table.fourth_program (h : Table t U A B D μ) (hp : pivot w ≠ 0) :
    Program initial 4 (fourth t U w) :=
  program_extend (h.third_program w) (h.fourth_product hp)

theorem Table.N_mem (h : Table t U A B D μ) (w : Eleven) (d : Thirteen) :
    N t U w d ∈ fourth t U w :=
  old_mem ((third t U w).add_mem (new_mem _ _) (old_mem (h.adjusted _ _ _)))

theorem Table.M_mem (h : Table t U A B D μ) (w : Eleven) (d : Thirteen) :
    M t U w d ∈ fourth t U w :=
  (fourth t U w).add_mem (new_mem _ _) (old_mem (old_mem (mul_C_mem _ (h.adjusted _ _ _))))

theorem Table.readout_mem (h : Table t U A B D μ) (w : Eleven) (d : Thirteen) :
    readout t U w d ∈ fourth t U w := by
  let R := fourth t U w
  have ht : T t U w ∈ R := new_mem _ _
  have hh : H t U w ∈ R := old_mem (new_mem _ _)
  have e : early ≤ R := le_sup_left.trans le_sup_left
  exact R.add_mem (R.add_mem (R.add_mem (R.add_mem (R.add_mem (mul_C_mem _ ht)
    (mul_C_mem _ hh)) (mul_C_mem _ (e h.quartic))) (e (old_const _)))
      (mul_C_mem _ (e h.linear))) (mul_C_mem _ (e h.square))

theorem Table.marked (h : Table t U A B D μ) (hs : armGuard z v) :
    oneProduct (fourth t U z.1) (V t U z v) :=
  one_mark (le_of_lt hs) (h.N_mem _ _) (h.M_mem _ _) (h.readout_mem _ _)

theorem freePart_mem (t U : ℝ[X]) (w : Eleven) :
    freePart t U w ∈ fourth t U w :=
  (fourth t U w).add_mem (mul_C_mem _ (new_mem _ _)) (mul_C_mem _ (old_mem (new_mem _ _)))

end
end StructureCompetition.Marks45
