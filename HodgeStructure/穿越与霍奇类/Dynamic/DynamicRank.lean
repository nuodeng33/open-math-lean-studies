import DynamicDouble
import DynamicStart
open Finset Filter OrderWindow
open scoped Topology Classical
noncomputable section
namespace ScalarDecision

variable {s n : ℕ} {T : Finset ℕ}

def waves (s : ℕ) (U : Finset ℕ) : Point s →L[ℝ] (U → ℝ) :=
  ContinuousLinearMap.pi (fun k : U => tangent s k.val)

theorem tangent_left (i : Fin s) (k : ℕ) :
    tangent s k (Pi.single i (1:ℝ),0) = (base s).2 i ^ k := by
  rw [tangent_eval]
  simp [Pi.single_apply]

theorem tangent_right (i : Fin s) (k : ℕ) :
    tangent s k (0,Pi.single i (1:ℝ)) = (k:ℝ)*(base s).2 i ^ (k-1) := by
  rw [tangent_eval]
  simp [Pi.single_apply]

theorem expand_dual {I : Type} [Fintype I] [DecidableEq I] (g : Module.Dual ℝ (I → ℝ)) (x : I → ℝ) :
    g x = ∑ i, g (Pi.single i (1:ℝ)) * x i := by
  have he : (∑ i, x i • (Pi.single i (1:ℝ) : I → ℝ)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    g x = g (∑ i, x i • (Pi.single i (1:ℝ) : I → ℝ)) := congrArg g he.symm
    _ = _ := by simp [map_sum,map_smul,mul_comm]

/-- Differentiating 2s distinct samples in the weights and locations of
s positive atoms yields a surjection. No assumption on the gaps. -/
theorem waves_full (hT : T.card = 2*s) : Function.Surjective (waves s T) := by
  change Function.Surjective (waves s T).toLinearMap
  apply LinearMap.dualMap_injective_iff.mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro g hg
  let v := fun k : T => g (Pi.single k (1:ℝ))
  have hm (x : Point s) : (∑ k : T, v k * tangent s k.val x) = 0 := by
    have hz : g (waves s T x) = 0 :=
      congrArg (fun f : Module.Dual ℝ (Point s) => f x) hg
    rw [expand_dual g _] at hz
    exact hz
  have hv : v = 0 := by
    apply double_unique (base s).2 (base_pos s).2 (base_distinct s) T hT
    · intro i
      simpa only [tangent_left] using hm (Pi.single i 1,0)
    intro i
    simpa only [tangent_right] using hm (0,Pi.single i 1)
  apply LinearMap.ext
  intro x
  rw [expand_dual]
  change (∑ k : T, v k * x k) = 0
  simp [hv]

theorem prescribe (h : T.card ≤ 2*s) (f : ℕ → ℝ) :
    ∃ x : Point s, ∀ k ∈ T, tangent s k x = f k := by
  obtain ⟨U,hsub,_,hu⟩ := exists_subsuperset_card_eq
    (subset_union_left (s₁ := T) (s₂ := range (2*s))) h
    ((card_range _).ge.trans (card_le_card subset_union_right))
  obtain ⟨x,hx⟩ := waves_full hu (fun k : U => f k.val)
  exact ⟨x, fun k hk => congrFun hx ⟨k,hsub hk⟩⟩

theorem leave_one (h : T.card < 2*s) {k : ℕ} (hk : k ∉ T) :
    ∃ x : Point s, (∀ j ∈ T, tangent s j x = 0) ∧ tangent s k x = 1 := by
  obtain ⟨x,hx⟩ := prescribe
    (T := insert k T) (s := s) (by rw [card_insert_of_notMem hk];omega)
    (fun j => if j = k then 1 else 0)
  refine ⟨x,fun j hj => ?_,by rw [hx _ (mem_insert_self _ _),ite_eq_left rfl]⟩
  rw [hx _ (mem_insert_of_mem hj),ite_eq_right (show j ≠ k by rintro rfl;contradiction)]

end ScalarDecision
end
