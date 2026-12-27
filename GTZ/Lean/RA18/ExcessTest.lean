module

public import RA18.SparseUniversalPrices
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A dual test for obstruction and its equality case under weak domination. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {S : Finset ι} {f c : ι → ℝ}

structure Test (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (S : Finset ι)
    (f c : ι → ℝ) : Prop where
  support : ∀ i ∉ S, f i = 0
  nz : f ≠ 0
  orth : ∀ x : Fin r → ℝ, ∑ i, (f i - c i) * (scaled A w *ᵥ x) i = 0
  small : sq c ≤ ∑ i, w i * f i ^ 2

theorem Test.exact_fit (hc : S.card = r) (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (ht : Test A w S f c) (hi : Wins A w S) :
    ∃ x, x ≠ 0 ∧ gap A w S x = 0 ∧ (scaled A w *ᵥ x) = c ∧
      ∀ i ∈ S, c i = w i * f i := by
  obtain ⟨x,hx⟩ := hi.interpolate ha hw hc (fun i => Real.sqrt (w i.val) * f i.val)
  have hy (i) (h : i ∈ S) : (A *ᵥ x) i = Real.sqrt (w i) * f i :=
    congrFun hx ⟨i,h⟩
  have hne : x ≠ 0 := by
    intro he
    apply ht.nz
    funext i
    by_cases h : i ∈ S
    · have hh := (hy i h).symm
      rw [he,mulVec_zero,Pi.zero_apply] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Real.sqrt_pos.mpr (hw i)).ne'
    exact ht.support i h
  let v := scaled A w *ᵥ x
  have hvi (i) (h : i ∈ S) : v i = w i * f i := by
    rw [show v i = _ from scaled_apply A w x i,hy i h,← mul_assoc,← pow_two,Real.sq_sqrt (hw i).le]
  have hp : ∑ i ∈ S, ((A *ᵥ x) i)^2 = ∑ i, w i * f i ^ 2 := by
    refine Eq.trans (sum_congr rfl (g := fun i => w i * f i ^ 2)
      (fun i h => by rw [hy i h,mul_pow,Real.sq_sqrt (hw i).le])) ?_
    exact sum_subset (subset_univ _) (fun i _ h => by simp [ht.support i h])
  have hq : ∑ i, (f i - c i) * v i = 0 := ht.orth x
  have hd : ∑ i, f i * v i = ∑ i, w i * f i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ S
    · rw [hvi i h]; ring
    simp [ht.support i h]
  have hs : sq v ≤ ∑ i, w i * f i ^ 2 :=
    (scaled_sq A hw x).trans_le ((hi x).trans_eq hp)
  have hl : sq (v - c) ≤ 0 := by
    simp only [sub_mul,sum_sub_distrib,hd] at hq
    have he : sq (v-c) = sq v + sq c - 2 * (∑ i, c i * v i) := by
      simp only [sq,Pi.sub_apply,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    linarith only [he,hq,hs,ht.small]
  have hv : v = c := sub_eq_zero.mp ((sq_zero_iff _).mp
    (le_antisymm hl (sq_nonnegative _)))
  refine ⟨x,hne,?_,hv,fun i h => hv ▸ hvi i h⟩
  simp only [sub_mul,sum_sub_distrib,hd,← hv] at hq
  rw [gap,hp,← scaled_sq A hw]
  change (∑ i, w i * f i ^ 2) - ∑ i, v i ^ 2 = 0
  simpa only [pow_two] using hq


theorem Test.loses (hc : S.card = r) (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (ht : Test A w S f c) :
    ∃ x, x ≠ 0 ∧ gap A w S x ≤ 0 := by
  by_cases hi : Wins A w S
  · obtain ⟨x,hx,hg,_⟩ := ht.exact_fit hc ha hw hi
    exact ⟨x,hx,hg.le⟩
  unfold Wins at hi
  push Not at hi
  obtain ⟨x,h⟩ := hi
  have hg : gap A w S x < 0 := sub_neg.mpr h
  exact ⟨x,fun e => hg.ne (e ▸ gap_zero _ _ _),hg.le⟩

theorem block (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    {D : Finset (Finset ι)} (hsub : tightSets A w ⊆ D)
    (ht : ∀ S : D, ∃ f c, Test A w S.val f c) : Obstructed A w := by
  intro T hc
  by_cases hi : Wins A w T
  · obtain ⟨f,c,h⟩ := ht ⟨T,hsub (mem_tight.mpr ⟨hc,hi⟩)⟩
    exact h.loses hc ha hw
  unfold Wins at hi
  push Not at hi
  obtain ⟨x,h⟩ := hi
  have hg : gap A w T x < 0 := sub_neg.mpr h
  exact ⟨x,fun e => hg.ne (e ▸ gap_zero _ _ _),hg.le⟩

end RA18.Weight.Excess
