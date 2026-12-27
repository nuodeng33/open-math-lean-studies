module

public import RA18.ExcessLocal
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Any given small family can be defeated strictly by nearby data of lower cost. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

theorem can_lower (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (hz : Zone r w) (ht : ∀ S ∈ T, S.card = r) (ho : blocked T (A,w))
    (hc : T.card ≤ Fintype.card ι) {V : Set (Space ι r)} (hv : V ∈ 𝓝 (A,w)) :
    ∃ d ∈ V, Function.Injective d.1.mulVec ∧ (∀ i, 0 < d.2 i) ∧
      (∑ i, d.2 i) < (∑ i, w i) ∧ blocked T d := by
  by_contra! hf
  have hh : ∀ᶠ d : Space ι r in 𝓝 (A,w), blocked T d → (∑ i, w i) ≤ ∑ i, d.2 i := by
    filter_upwards [hv,regular ha hw] with d hd hr he
    exact le_of_not_gt fun h => hf d hd hr.1 hr.2 h he
  exact (at_active ha hw hz ht ho hh).excess.not_ge
    ((card_filter_le _ _).trans hc)

theorem raise_cost (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (x : Fin r → ℝ) (s : ℝ) :
    cost A (drift w w s) x = (1+s) * cost A w x := by
  unfold cost drift
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem slacken (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (ho : blocked T (A,w)) {t : ℝ} (ht : (∑ i, w i) < t)
    {V : Set (Space ι r)} (hv : V ∈ 𝓝 (A,w)) :
    ∃ d ∈ V, Function.Injective d.1.mulVec ∧ (∀ i, 0 < d.2 i) ∧
      (∑ i, d.2 i) < t ∧ ∀ S ∈ T, ¬ Wins d.1 d.2 S := by
  let f : ℝ → Space ι r := fun s => (A,drift w w s)
  have hl : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (A,w)) := by
    have h : Continuous f := by unfold f drift;fun_prop
    simpa only [show f 0 = (A,w) by simp [f,show drift w w 0 = w by ext; simp [drift]]]
      using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hh : ∀ᶠ d : Space ι r in 𝓝 (A,w), (∑ i, d.2 i) < t :=
    (show Continuous fun d : Space ι r => ∑ i, d.2 i by fun_prop).continuousAt.eventually
      (gt_mem_nhds ht)
  obtain ⟨s,hs,hv',hreg,hlo⟩ := (small_positive.and ((hl.eventually
    (show ∀ᶠ d in 𝓝 (A,w), d ∈ V from hv)).and
      ((hl.eventually (regular ha hw)).and (hl.eventually hh)))).exists
  refine ⟨f s,hv',hreg.1,hreg.2,hlo,?_⟩
  intro S hS h
  obtain ⟨x,hx,hg⟩ := ho S hS
  have hl' : (1+s) * cost A w x ≤ ∑ i ∈ S, ((A *ᵥ x) i)^2 :=
    (raise_cost A w x s).symm.trans_le (h x)
  exact (mul_lt_mul_of_pos_right (show (1:ℝ) < 1+s by linarith) (cost_pos ha hw hx)).not_ge
    (by simpa only [one_mul] using hl'.trans (sub_nonpos.mp hg))

theorem escape (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (hz : Zone r w) (ht : ∀ S ∈ T, S.card = r) (ho : blocked T (A,w))
    (hc : T.card ≤ Fintype.card ι) {V : Set (Space ι r)} (hv : V ∈ 𝓝 (A,w)) :
    ∃ d ∈ V, Function.Injective d.1.mulVec ∧ (∀ i, 0 < d.2 i) ∧
      (∑ i, d.2 i) < (∑ i, w i) ∧ ∀ S ∈ T, ¬ Wins d.1 d.2 S := by
  obtain ⟨d,hd,hA,hw',ho',h⟩ := can_lower ha hw hz ht ho hc (interior_mem_nhds.mpr hv)
  exact slacken hA hw' h ho' (mem_interior_iff_mem_nhds.mp hd)

end RA18.Weight.Excess
