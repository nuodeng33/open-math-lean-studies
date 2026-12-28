module

public import StructureCompetition.PencilSelection.JetBounds

/-!
# Coordinates of the dyadic box

ONE-DIRECTION.md §1. The point is interpreted exactly in ordinary
real coordinates. The coordinate and constant models have zero
nonlinear remainder.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def seedPoint (s : List ℤ) : SeedVector := fun i => ((s[i.val]?.getD 0 : ℤ):ℝ)/jetUnit

def seedGood (s : List ℤ) : Prop :=
  s.length = 43 ∧ s.all (fun a => decide (2*a.natAbs ≤ jetUnit)) = true

def slot (i : ℕ) (x : SeedVector) : ℝ := if h : i < 43 then x ⟨i,h⟩ else 0

theorem jetUnit_pos : (0:ℝ) < jetUnit := by unfold jetUnit;positivity

theorem slot_abs (i : ℕ) (x : SeedVector) : |slot i x| ≤ ‖x‖ := by
  by_cases hi : i < 43
  · simpa only [slot,dite_eq_left hi,Real.norm_eq_abs] using norm_le_pi_norm x ⟨i,hi⟩
  simp [slot,hi]

theorem seedGood.bound {s : List ℤ} (h : seedGood s) (i : ℕ) :
    |slot i (seedPoint s)| ≤ 1/2 := by
  by_cases hi : i < 43
  · have he : i < s.length := by rw [h.1];exact hi
    have hm := of_decide_eq_true (List.all_eq_true.mp h.2 _ (List.getElem_mem he))
    have hc : (2:ℝ)*(s[i].natAbs:ℝ) ≤ jetUnit := by exact_mod_cast hm
    rw [Nat.cast_natAbs,Int.cast_abs] at hc
    rw [slot,dite_eq_left hi,seedPoint,List.getElem?_eq_getElem he,Option.getD_some,
      abs_div,abs_of_pos jetUnit_pos,div_le_iff₀ jetUnit_pos]
    linarith
  norm_num [slot,hi]

theorem jet_constant (p : SeedVector) (u : DyadicJet) (a : ℝ)
    (he : a = u.value) (hm : |a| ≤ u.mass) (hz : ∀ k, u.row k = 0) :
    JetModels p u (fun _ => a) := by
  refine ⟨.const _,he,fun _ _ => hm,?_,?_⟩
  · intro x _ y _
    rw [sub_self,abs_zero]
    positivity
  intro x _ y _
  simp only [DyadicJet.evaluate,DyadicJet.entry,hz,Int.cast_zero,zero_div,zero_mul,
    Finset.sum_const_zero,sub_self,abs_zero]
  have := jetRadius_pos
  positivity

theorem models_nil (p : SeedVector) : JetModels p jetNil (fun _ => 0) :=
  jet_constant p _ 0 (by simp [DyadicJet.value,jetNil]) (by simp [jetNil]) (fun _ => rfl)

theorem models_one (p : SeedVector) : JetModels p jetOne (fun _ => 1) :=
  jet_constant p _ 1 (by simp [DyadicJet.value,jetOne,jetScale]) (by simp [jetOne]) (fun _ => rfl)

theorem models_half (p : SeedVector) : JetModels p jetHalf (fun _ => -1/2) :=
  jet_constant p _ (-1/2) (by norm_num [DyadicJet.value,jetHalf,jetScale,jetUnit])
    (by norm_num [jetHalf]) (fun _ => rfl)

theorem jetParam_evaluate (s : List ℤ) (i : ℕ) (x : SeedVector) :
    (jetParam s i).evaluate x = slot i x := by
  unfold DyadicJet.evaluate
  by_cases hi : i < 43
  · rw [Finset.sum_eq_single_of_mem ⟨i,hi⟩ (Finset.mem_univ _)]
    · simp [DyadicJet.entry,jetParam,slot,hi,jetScale,jetUnit_pos.ne']
    intro j _ hj
    have hn : j.val ≠ i := fun h => hj (Fin.ext h)
    simp [DyadicJet.entry,jetParam,hn]
  rw [slot,dite_eq_right hi]
  exact Finset.sum_eq_zero (fun j _ => by
    have hn : j.val ≠ i := by omega
    simp [DyadicJet.entry,jetParam,hn])

theorem slot_sub (i : ℕ) (x y : SeedVector) : slot i (x-y) = slot i x-slot i y := by
  unfold slot
  split <;> simp

theorem seedGood.model {s : List ℤ} (h : seedGood s) (i : ℕ) :
    JetModels (seedPoint s) (jetParam s i) (slot i) := by
  constructor
  · unfold slot
    by_cases hi : i < 43
    · simp only [dite_eq_left hi]
      exact .linear (LinearMap.proj (φ := fun _ : Fin 43 => ℝ) ⟨i,hi⟩)
    simp only [dite_eq_right hi]
    exact .const _
  · by_cases hi : i < 43
    · simp [slot,hi,seedPoint,jetParam,DyadicJet.value,jetScale]
    have hl : s.length ≤ i := by rw [h.1];omega
    simp [slot,hi,jetParam,DyadicJet.value,List.getElem?_eq_none hl]
  · intro x hx
    have h₁ := (slot_abs i (x-seedPoint s)).trans
      (show ‖x-seedPoint s‖ ≤ jetRadius by rw [← dist_eq_norm];exact Metric.mem_closedBall.mp hx)
    have hr : jetRadius ≤ 1/2 := by norm_num [jetRadius]
    rw [slot_sub] at h₁
    have h₂ := abs_add_le (slot i x-slot i (seedPoint s)) (slot i (seedPoint s))
    rw [sub_add_cancel] at h₂
    exact h₂.trans ((add_le_add (h₁.trans hr) (h.bound i)).trans (by norm_num [jetParam]))
  · intro x _ y _
    simpa only [slot_sub,jetParam,Nat.cast_one,one_mul] using slot_abs i (x-y)
  intro x _ y _
  simp [jetParam_evaluate,slot_sub,show (jetParam s i).curve = 0 from rfl]

end
end StructureCompetition.PencilSelection
