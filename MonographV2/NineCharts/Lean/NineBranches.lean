module
public import NineContinuation

/-! Combine nine disjoint neighborhoods and use the fourth-degree
coefficient in the twelfth-degree factor as the distinguishing coordinate. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

open _root_.MultiplicationBudget.Nine.Dyadic
open Filter Topology Metric

structure NineBoxes (centres : Fin 9 → ZVec) : Prop where
  bounds : ∀ i, ∃ (R : ZMat) (J : RI 31) (f : QBox), Checks (centres i) R J f
  order : ∀ i j, i < j → centres i 3 + size < centres j 3 - size

variable {c : Fin 9 → ZVec}

def Selected (z : Fin 9 → Vec) := StrictMono (fun i => z i 3) ∧ ∀ i, RegularRoot (z i)

theorem NineBoxes.initial_points (b : NineBoxes c) : ∃ z, Selected z := by
  choose R J f h using b.bounds
  choose x hsize u using fun i => (h i).start
  refine ⟨fun i => unpack (c i) + x i,?_,fun i => ?_⟩
  · intro i j hij
    have hl := (spread_mem (c i) size 3 (x i) (hsize i)).2
    have hr := (spread_mem (c j) size 3 (x j) (hsize j)).1
    apply lt_of_mul_lt_mul_left _ I.scale_pos.le
    exact lt_of_le_of_lt hl (lt_of_lt_of_le
      (by exact_mod_cast b.order i j hij) hr)
  exact ⟨u i,(h i).valid _ (hsize i),(h i).regular (hsize i)⟩

def Solutions (p : Space) (v : Fin 9 → Vec) : Prop :=
  StrictMono (fun i => v i 3) ∧ (∀ i, Accept p (v i)) ∧
  (p.1 ≠ 0 → Function.Injective (fun i => realize (input p.1 (v i))))

theorem selected_near {z : Fin 9 → Vec} (h : Selected z) :
    ∃ u : Fin 9 → Space → Vec, (∀ i, AnalyticAt ℝ (u i) origin ∧ u i origin = z i) ∧
      ∀ᶠ p in 𝓝 origin, Solutions p (fun i => u i p) := by
  choose u ha hb he using fun i => continue_point _ (h.2 i)
  have ht (i : Fin 9) : Tendsto (fun p => u i p 3) (𝓝 origin) (𝓝 (z i 3)) := by
    rw [←hb i]
    exact ((continuous_apply (3:Ix)).continuousAt.comp (ha i).continuousAt).tendsto
  have ord : ∀ᶠ p in 𝓝 origin, ∀ i j, i < j → u i p 3 < u j p 3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · obtain ⟨b,hb,hc⟩ := exists_between (h.1 hij)
      filter_upwards [(ht i).eventually (gt_mem_nhds hb),
        (ht j).eventually (lt_mem_nhds hc)] with p hp hq
      exact fun _ => lt_trans hp hq
    exact Eventually.of_forall fun _ e => (hij e).elim
  refine ⟨u,fun i => ⟨ha i,hb i⟩,?_⟩
  filter_upwards [ord,eventually_all.mpr he] with p mono acc
  have hmono : StrictMono (fun i => u i p 3) := fun _ _ e => mono _ _ e
  refine ⟨hmono,acc,?_⟩
  intro hs i j eq
  have e := congrArg readBack eq
  dsimp only at e
  rw [((acc i).2.2.2 hs).1,((acc j).2.2.2 hs).1] at e
  apply hmono.injective
  exact (fourth_slot _ _).symm.trans ((congrFun e 3).trans (fourth_slot _ _))

/-- One common scale bound works for either sign and all labels in a ball. -/
theorem NineBoxes.analytic_family (b : NineBoxes c) :
    ∃ (u : Fin 9 → Space → Vec) (ε : ℝ), 0 < ε ∧ (∀ i, AnalyticAt ℝ (u i) origin) ∧
      ∀ (s : ℝ) (y : Vec), |s| < ε → ‖y - label‖ < ε →
        Solutions (s,y) (fun i => u i (s,y)) := by
  obtain ⟨z,hz⟩ := b.initial_points
  obtain ⟨u,an,h⟩ := selected_near hz
  obtain ⟨ε,he,hn⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨u,ε,he,fun i => (an i).1,fun s y hs hy => hn ?_⟩
  change dist (s,y) ((0:ℝ),label) < ε
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,dist_eq_norm]
  exact ⟨hs,hy⟩

#print axioms NineBoxes.initial_points
#print axioms selected_near
#print axioms NineBoxes.analytic_family
end
end MultiplicationBudget.Nine
