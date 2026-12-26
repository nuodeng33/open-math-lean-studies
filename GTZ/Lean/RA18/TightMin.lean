module

public import RA18.ComplementBalance
public import RA18.StrictAlternative
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Among minimum obstructions with fixed rows, minimize the number
of tight sets. A budget direction nonnegative on every chosen null
witness is then neutral on each witness. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}
open Filter Topology
open scoped Classical

def tightSets (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) : Finset (Finset ι) :=
  univ.filter fun S => S.card = r ∧ Wins A w S

theorem mem_tight {S : Finset ι} : S ∈ tightSets A w ↔ S.card = r ∧ Wins A w S := by
  simp [tightSets]

structure TightMin (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) : Prop extends Minimum A w where
  few : ∀ v, Minimum A v → (tightSets A w).card ≤ (tightSets A v).card

theorem tighten (hm : Minimum A w) :
    ∃ v, TightMin A v ∧ ∑ i, v i = ∑ i, w i := by
  have h : ∃ k, ∃ v, Minimum A v ∧ (tightSets A v).card=k :=
    ⟨_,w,hm,rfl⟩
  obtain ⟨v,hv,hc⟩ := Nat.find_spec h
  refine ⟨v,⟨hv,?_⟩,le_antisymm (hv.least A w hm.full hm.pos hm.lost)
    (hm.least A v hv.full hv.pos hv.lost)⟩
  exact fun u hu => hc.le.trans (Nat.find_min' h ⟨u,hu,rfl⟩)

def drift (w v : ι → ℝ) (t : ℝ) (i : ι) := w i + t * v i

theorem drift_pos (hw : ∀ i, 0 < w i) (v : ι → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ i, 0 < drift w v t i := by
  rw [Filter.eventually_all]
  intro i
  have he : Continuous fun t => -(drift w v t i) :=
    (continuous_const.add (continuous_id.mul continuous_const)).neg
  have hz : -(drift w v 0 i) < 0 := by simpa [drift] using hw i
  exact (negative_near he hz).mono fun t ht => neg_lt_zero.mp ht

theorem drift_eq (A : Matrix ι (Fin r) ℝ) (w v : ι → ℝ) (t : ℝ) (S : Finset ι)
    (x : Fin r → ℝ) :
    gap A (drift w v t) S x = gap A w S x - t * cost A v x := by
  unfold gap cost drift
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,sub_add_eq_sub_sub]

theorem drift_inactive (A : Matrix ι (Fin r) ℝ) (w v : ι → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ S : Finset ι, ¬ Wins A w S → ¬ Wins A (drift w v t) S := by
  rw [Filter.eventually_all]
  intro S
  by_cases hs : Wins A w S
  · exact Eventually.of_forall fun _ he => (he hs).elim
  unfold Wins at hs
  push Not at hs
  obtain ⟨x,hx⟩ := hs
  have hz : gap A w S x < 0 := sub_neg.mpr hx
  have he : Continuous fun t => gap A w S x - t*cost A v x :=
    continuous_const.sub (continuous_id.mul continuous_const)
  filter_upwards [negative_near he (by simpa using hz)] with t ht _ hn
  rw [← drift_eq] at ht
  exact ht.not_ge (sub_nonneg.mpr (hn x))

def pickNull (hm : Minimum A w) (S : ↥(tightSets A w)) : Fin r → ℝ :=
  Classical.choose (hm.lost S.val (mem_tight.mp S.property).1)

theorem pickNull_ok (hm : Minimum A w) (S : ↥(tightSets A w)) :
    pickNull hm S ≠ 0 ∧ gap A w S.val (pickNull hm S) = 0 := by
  have hx := Classical.choose_spec (hm.lost S.val (mem_tight.mp S.property).1)
  exact ⟨hx.1,le_antisymm hx.2 (sub_nonneg.mpr ((mem_tight.mp S.property).2 _))⟩


theorem Minimum.move_support (hm : Minimum A w)
    (z : ↥(tightSets A w) → Fin r → ℝ)
    (hz : ∀ S, z S ≠ 0 ∧ gap A w S.val (z S) = 0) (v : ι → ℝ)
    (ht : ∑ i, v i ≤ 0) (hp : ∀ S, 0 ≤ cost A v (z S)) :
    (∑ i, v i) = 0 ∧ ∃ t : ℝ, 0 < t ∧ Minimum A (drift w v t) ∧
      tightSets A (drift w v t) ⊆ tightSets A w := by
  obtain ⟨t,ht',hpos,hkeep⟩ := (small_positive.and
    ((drift_pos hm.pos v).and (drift_inactive A w v))).exists
  let u := drift w v t
  have hsub : tightSets A u ⊆ tightSets A w := by
    intro S hS
    obtain ⟨hc,hq⟩ := mem_tight.mp hS
    exact mem_tight.mpr ⟨hc,Classical.byContradiction fun h => hkeep S h hq⟩
  have hlose : Obstructed A u := by
    intro S hc
    by_cases hs : Wins A w S
    · let T : ↥(tightSets A w) := ⟨S,mem_tight.mpr ⟨hc,hs⟩⟩
      obtain ⟨hx,hg⟩ := hz T
      refine ⟨_,hx,?_⟩
      rw [show S = T.val from rfl,drift_eq,hg]
      exact sub_nonpos.mpr (mul_nonneg ht'.le (hp T))
    have hu : ¬ Wins A u S := hkeep S hs
    unfold Wins at hu
    push Not at hu
    obtain ⟨x,hx⟩ := hu
    have hg : gap A u S x < 0 := sub_neg.mpr hx
    exact ⟨x,fun he => hg.ne (he ▸ gap_zero A u S),hg.le⟩
  have hsum : ∑ i, u i = ∑ i, w i := by
    refine le_antisymm ?_ (hm.least A u hm.full hpos hlose)
    dsimp [u,drift]
    rw [sum_add_distrib,← mul_sum]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht'.le ht)
  have hu : Minimum A u := by
    refine ⟨hm.full,hpos,hlose,?_⟩
    intro κ _ B d hB hd hb
    exact hsum.le.trans (hm.least B d hB hd hb)
  refine ⟨?_,t,ht',hu,hsub⟩
  unfold u drift at hsum
  rw [sum_add_distrib,← mul_sum] at hsum
  exact (mul_eq_zero.mp (show t * (∑ i, v i) = 0 by linarith)).resolve_left ht'.ne'

theorem TightMin.capture (hm : TightMin A w)
    (z : ↥(tightSets A w) → Fin r → ℝ)
    (hz : ∀ S, z S ≠ 0 ∧ gap A w S.val (z S) = 0) (v : ι → ℝ)
    (ht : ∑ i, v i ≤ 0) (hp : ∀ S, 0 ≤ cost A v (z S)) :
    (∑ i, v i = 0 ∧ ∀ S, cost A v (z S) = 0) ∧
      ∃ t : ℝ, 0 < t ∧ ∀ S : ↥(tightSets A w), Wins A (drift w v t) S.val := by
  obtain ⟨hsum,t,ht',hu,hsub⟩ := hm.toMinimum.move_support z hz v ht hp
  let u := drift w v t
  have he := eq_of_subset_of_card_le hsub (hm.few _ hu)
  refine ⟨?_,t,ht',fun S => (mem_tight.mp (show S.val ∈ tightSets A u by rw [he];exact S.property)).2⟩
  constructor
  · exact hsum
  intro S
  have hs : S.val ∈ tightSets A u := he.symm ▸ S.property
  have hx : 0 ≤ gap A u S.val (z S) :=
    sub_nonneg.mpr ((mem_tight.mp hs).2 _)
  rw [drift_eq,(hz S).2] at hx
  exact le_antisymm (le_of_mul_le_mul_left (by linarith) ht') (hp S)

theorem neutral (hm : TightMin A w) (v : ι → ℝ)
    (ht : ∑ i, v i ≤ 0) (hp : ∀ S, 0 ≤ cost A v (pickNull hm.toMinimum S)) :
    ∑ i, v i = 0 ∧ ∀ S, cost A v (pickNull hm.toMinimum S) = 0 :=
  (hm.capture _ (pickNull_ok hm.toMinimum) v ht hp).1

theorem prices (hm : TightMin A w) :
    ∃ p : ↥(tightSets A w) → ℝ, (∀ S, 0 < p S) ∧
      ∀ i, ∑ S, p S * ((A *ᵥ pickNull hm.toMinimum S) i)^2 = 1 := by
  let M : Matrix ↥(tightSets A w) ι ℝ :=
    Matrix.of fun S i => ((A *ᵥ pickNull hm.toMinimum S) i)^2
  apply price_sum M
  have he (v : ι → ℝ) (S) : (M *ᵥ v) S = cost A v (pickNull hm.toMinimum S) :=
    sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [he]
  exact neutral hm

end RA18.Weight
