module

public import RankCompetition.TR05.BandDiff
public import RankCompetition.TR05.BandRoom

/-!
Place each complete pair into a chosen row. The other rows constrain
two coefficients of its motion, exactly the two supplied by a fresh
projected edge. The equations recover even the coefficient at home.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable {H R J : Type} {E : Chart H R} {C : Chart K Q}

variable {k : ℕ}

def group (a : Fin k → J) (b : J) := univ.filter fun i => a i = b

@[simp] theorem in_group (a : Fin k → J) (b : J) (i : Fin k) :
    i ∈ group a b ↔ a i = b := by simp [group]

namespace Split

variable (s : Split E C J)

theorem zero_of (j : J) (v : Pt H) (h : ∀ b, j ≠ b → s.rate b v = 0) :
    ∀ b, s.rate b v = 0 := by
  intro b
  by_cases e : j = b
  · subst b
    exact s.last j v (fun i hi => h i hi.symm)
  exact h b e

theorem recover (i : J) (z : Jet K) (w : Local H)
    (h : s.short i z w = 0) (ho : ∀ b, i ≠ b → s.small b w = 0) : w = 0 := by
  have ha := s.zero_of i w.1.2 (fun b hb => congrArg Prod.fst (ho b hb))
  have hb := s.zero_of i w.2 (fun b hi => congrArg Prod.snd (ho b hi))
  refine Prod.ext (Prod.ext ?_ (s.zero _ ha ?_)) (s.zero _ hb ?_)
  · simpa [short,ha] using congrArg (fun u => u.1.1) h
  · simpa [short,hb] using congrArg (fun u => u.1.2) h
  exact congrArg Prod.snd h

variable [Fintype R] [Fintype Q]

theorem collect (a : Fin k → J) (z : Fin k → Jet K) (w : Fin k → Local H) (b : J) :
    s.proj b (∑ i, main E (s.stack (a i) (z i)) (w i)) =
    (∑ i ∈ group a b, main C (z i) (s.short b (z i) (w i))) +
      ∑ i ∈ (group a b)ᶜ, side C (z i) (s.small b (w i)) := by
  rw [map_sum,← sum_add_sum_compl (group a b)]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [s.project,ite_eq_left ((in_group _ _ _).mp hi)]
  refine sum_congr rfl fun i hi => ?_
  rw [s.project,ite_eq_right (mt (in_group _ _ _).mpr (mem_compl.mp hi))]

include s in
theorem fitted (a : Fin k → J) (z : Fin k → Jet K)
    (hz : ∀ b, Room C (group a b) z) : Fits E k := by
  refine ⟨fun i => s.stack (a i) (z i),?_⟩
  intro w hw
  have h (b : J) := cancel C (hz b) (fun i => s.short b (z i) (w i)) (fun i => s.small b (w i))
    ((s.collect a z w b).symm.trans ((congrArg (s.proj b) hw).trans (map_zero _)))
  funext i
  exact s.recover (a i) (z i) (w i) ((h (a i)).1 i (by simp))
    (fun b hb => (h b).2 i (by simp [hb]))

variable [Fintype J] [Fintype K]

include s in
theorem divide (a : Fin k → J)
    (hf : ∀ b, Fits C (group a b).card)
    (hc : ∀ b, (group a b).card * (2 * Fintype.card K + 1) +
      ((group a b)ᶜ).card * 2 ≤ Fintype.card Q) :
    Fits E k := by
  obtain ⟨z,hz⟩ := (General.all univ (P:=fun b => Room C (group a b))
    (fun b _ => general_room C (hf b) (hc b))).some
  exact s.fitted a z (fun b => hz b (mem_univ _))

end Split

end RankCompetition.TR05.Confluence.Band
