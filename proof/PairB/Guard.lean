module

public import PairB.Columns
public import PairB.Adjustment

/-! The nonzero residue condition costs nothing after closure, even with both terminal factors fixed. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
noncomputable section

variable {z : Data} {v w : Triple} {b B t : ℝ}

lemma cont_adjust {α : Type*} [TopologicalSpace α] {d : α → Data}
    {r : α → ℝ} {u : α → Triple} (hd : Continuous d) (hr : Continuous r)
    (hu : Continuous u) : Continuous (fun i => adjust (d i) (r i) (u i)) := by
  have hy := cont_y hd hr
  unfold adjust
  refine hd.fst.prodMk (Continuous.prodMk ?_ ?_)
  all_goals
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop

lemma drop_exception (u : ℝ → Data) (h : Continuous u)
    (hu : ∀ t : ℝ, t ≠ 0 → u t ∈ closure realized) (a : ℝ) :
    u a ∈ closure realized := by
  by_cases ha : a = 0
  · subst a
    apply isClosed_closure.mem_of_tendsto
      ((h.continuousAt (x := 0)).continuousWithinAt (s := {(0:ℝ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hu t ht
  exact hu _ ha

def moveH (z : Data) (t : ℝ) : Data := (Function.update z.1 4 t,z.2)

lemma cont_moveH (z : Data) : Continuous (moveH z) := by
  unfold moveH
  refine Continuous.prodMk ?_ continuous_const
  apply continuous_pi
  intro j
  by_cases h : j = 4 <;> simp [Function.update,h] <;> fun_prop

lemma exactTrial.mem (h : exactTrial z b B) : z ∈ closure realized := by
  let u := fun t => direct (moveH z t) b B
  have hc : Continuous u := by
    have hv := cont_moveH z
    apply cont_adjust hv continuous_const
    have hq : Continuous (fun i => atScale (moveH z i) b) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [atScale] <;> fun_prop
    exact (show Continuous (fun _ : ℝ => B) from continuous_const).smul hq
  have he : u (z.1 4) = z := by simp [u,moveH,h.direct_id]
  rw [←he]
  refine drop_exception u hc ?_ _
  intro t ht
  apply subset_closure
  exact ⟨by change (Function.update z.1 4 t) 4 ≠ 0;simpa, b,B,direct_trial ..⟩

end
end MultiplicationBudget.PairB
