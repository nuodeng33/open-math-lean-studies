module

public import Survivor
public import FiniteLaws

@[expose] public section

/-! The smooth extension, not the discontinuous update, fixes the limit. A
positive sum in the intercept equation forces every persistent readout to
vanish. Nonnegative summands in the readout equation force all the selected
preactivations to vanish as well. -/
noncomputable section
open Filter Set
open scoped Topology
namespace MAIS.CoinLine
open Chamber
variable {L m : ℕ} {η : ℝ} {T : ℕ → Net m} {S : Net m}
    {K : Pattern m (Fin L)}

def nullRows (K : Pattern m (Fin L)) (S : Net m) : Prop :=
  ∀ j i, i ∈ K j → (S j).1 = 0 ∧ z (S j).2 i = 0

theorem pure_analytic (L : ℕ) (η : ℝ) (K : Pattern m (Fin L)) :
    AnalyticOnNhd ℝ (pureMap L η K) univ := extension_analytic _ _ _ _ _

theorem fixed_null (hη : 0 < η) (hf : pureMap L η K S = S)
    (hn : ∀ j i, i ∈ K j → 0 ≤ z (S j).2 i) : nullRows K S := by
  let w := fun i : Fin L =>
    1 / (L : ℝ) * Smooth.residual (margin train (fun _ => 1) K i S) * 1
  have hp (i : Fin L) : 0 < w i := by
    have := Lpos i
    unfold w Smooth.residual
    positivity
  intro j i hi
  have hej := congrFun hf j
  unfold pureMap at hej
  rw [extension_formula] at hej
  have ha : (S j).1 + η * (∑ k ∈ K j, w k * z (S j).2 k) = (S j).1 :=
    congrArg Prod.fst hej
  have hu : (S j).2.1 + η * (S j).1 * (∑ k ∈ K j, w k) = (S j).2.1 :=
    congrArg (fun p => p.2.1) hej
  have hu0 : η * (S j).1 * (∑ k ∈ K j, w k) = 0 := add_eq_left.mp hu
  have ha0 : ∑ k ∈ K j, w k * z (S j).2 k = 0 :=
    (mul_eq_zero.mp (add_eq_left.mp ha)).resolve_left hη.ne'
  have hs : 0 < ∑ k ∈ K j, w k := Finset.sum_pos (fun k _ => hp k) ⟨i,hi⟩
  refine ⟨(mul_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_right hs.ne')).resolve_left hη.ne',?_⟩
  exact le_antisymm (nonpos_of_mul_nonpos_right
    ((Finset.single_le_sum (f := fun k => w k * z (S j).2 k)
      (fun k hk => mul_nonneg (hp k).le (hn j k hk)) hi).trans_eq ha0) (hp i))
    (hn j i hi)

theorem Traj.follows_pure (hT : Traj L η T) (hη : 0 ≤ η)
    (hn : ∀ n, ¬recruited L (T n)) :
    ∀ᶠ n in atTop, T (n+1) = pureMap L η (persistent L T) (T n) := by
  filter_upwards [hT.masks_stabilize hη hn] with n h
  have he : actual train (T n) = persistent L T := funext h
  rw [hT n,pure_step,he]

theorem Traj.persistent_nonempty (hT : Traj L η T) (hη : 0 ≤ η)
    (hn : ∀ n, ¬recruited L (T n)) (hd : ∀ n, ¬dead L (T n)) :
    ∃ j i, i ∈ persistent L T j := by
  obtain ⟨n,h⟩ := (hT.masks_stabilize hη hn).exists
  by_contra hno
  apply hd n
  intro j i
  exact not_lt.mp fun hi => hno ⟨j,i,(h j) ▸ mem_mask.mpr hi⟩

theorem Traj.null_limit (hT : Traj L η T) (hη : 0 < η)
    (hn : ∀ n, ¬recruited L (T n)) :
    ∃ S, Tendsto T atTop (𝓝 S) ∧ pureMap L η (persistent L T) S = S ∧
      nullRows (persistent L T) S := by
  obtain ⟨b,hb⟩ := hT.limit_of_no_recruitment hη.le hn
  have he : pureMap L η (persistent L T) b = b := by
    have h1 := (pure_analytic L η (persistent L T) b (mem_univ _)).continuousAt.tendsto.comp hb
    have h2 := (tendsto_add_atTop_iff_nat 1).mpr hb
    exact tendsto_nhds_unique h1 (h2.congr' (hT.follows_pure hη.le hn))
  refine ⟨b,hb,he,fixed_null hη he ?_⟩
  intro j i hi
  exact ge_of_tendsto
    ((analytic_gate j (train i) b).continuousAt.tendsto.comp hb)
    (Eventually.of_forall fun n => (mem_persistent.mp hi n).le)

#print axioms Traj.null_limit
end MAIS.CoinLine
