module

public import RA18.ExcessTest
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Removing inactive labels from a finite family at a local minimum. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


abbrev Space (ι : Type) (r : ℕ) := Matrix ι (Fin r) ℝ × (ι → ℝ)

def loss (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (S : Finset ι) :=
  ∃ x, x ≠ 0 ∧ gap A w S x ≤ 0

def blocked (T : Finset (Finset ι)) (d : Space ι r) :=
  ∀ S ∈ T, loss d.1 d.2 S

def active (T : Finset (Finset ι)) (d : Space ι r) :=
  T.filter fun S => Wins d.1 d.2 S


def Zone (r : ℕ) (w : ι → ℝ) :=
  (∑ i, w i) < (r:ℝ) ∧ ∀ S : Finset ι, S.card ≤ r+1 → (∑ i ∈ S, w i) < 1

theorem Zone.small (hp : ∀ i, 0 < w i) (hr : 1 ≤ r)
    (hb : (∑ i, w i) < 1) : Zone r w := by
  refine ⟨hb.trans_le (by exact_mod_cast hr),fun S _ => ?_⟩
  exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun i _ _ => (hp i).le)) hb

theorem Zone.endpoint (hp : ∀ i, 0 < w i) (hr : 2 ≤ r) (hn : r+1 < Fintype.card ι)
    (hb : (∑ i, w i) ≤ 1) : Zone r w := by
  have hr' : 1 < (r:ℝ) := by exact_mod_cast (show 1 < r by omega)
  refine ⟨hb.trans_lt hr',fun S hc => ?_⟩
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset ι).card by rw [card_univ];exact hc.trans_lt hn)
  have h := sum_le_sum_of_subset_of_nonneg (f := w) (subset_univ (insert i S))
    (fun j _ _ => (hp j).le)
  rw [sum_insert hi] at h
  linarith only [h,hb,hp i]

theorem Zone.lt (hz : Zone r w) (i : ι) : w i < 1 := by
  simpa only [sum_singleton] using hz.2 {i} (by simp)

theorem Zone.near (hz : Zone r w) (A : Matrix ι (Fin r) ℝ) :
    ∀ᶠ d : Space ι r in 𝓝 (A,w), Zone r d.2 := by
  have hs (S : Finset ι) : Continuous fun d : Space ι r => ∑ i ∈ S, d.2 i := by fun_prop
  refine ((hs univ).continuousAt.eventually (gt_mem_nhds hz.1)).and ?_
  rw [Filter.eventually_all]
  intro S
  by_cases hc : S.card ≤ r+1
  · exact ((hs S).continuousAt.eventually (gt_mem_nhds (hz.2 S hc))).mono fun _ h _ => h
  exact Eventually.of_forall fun _ h => (hc h).elim

structure Local (T : Finset (Finset ι)) (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) : Prop where
  full : Function.Injective A.mulVec
  pos : ∀ i, 0 < w i
  budget : Zone r w
  rank : ∀ S ∈ T, S.card = r
  tight : ∀ S ∈ T, Wins A w S
  obstruction : blocked T (A,w)
  fence : ∀ᶠ d : Space ι r in 𝓝 (A,w), blocked T d → (∑ i, w i) ≤ ∑ i, d.2 i

variable {T : Finset (Finset ι)}

structure Few (T : Finset (Finset ι)) (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    : Prop extends Local T A w where
  least : ∀ (T' : Finset (Finset ι)) (B : Matrix ι (Fin r) ℝ) (v : ι → ℝ),
    Local T' B v → T.card ≤ T'.card

theorem choose_few (h : Local T A w) :
    ∃ (T' : Finset (Finset ι)) (B : Matrix ι (Fin r) ℝ) (v : ι → ℝ),
      Few T' B v ∧ T'.card ≤ T.card := by
  have he : ∃ m, ∃ (V : Finset (Finset ι)) (H : Matrix ι (Fin r) ℝ) (u : ι → ℝ),
      Local V H u ∧ V.card = m := ⟨_,T,A,w,h,rfl⟩
  obtain ⟨V,H,u,hl,hc⟩ := Nat.find_spec he
  exact ⟨V,H,u,⟨hl,fun W B d h' => hc.le.trans (Nat.find_min' he ⟨W,B,d,h',rfl⟩)⟩,
    hc.le.trans (Nat.find_min' he ⟨T,A,w,h,rfl⟩)⟩

theorem regular (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) :
    ∀ᶠ d : Space ι r in 𝓝 (A,w), Function.Injective d.1.mulVec ∧ ∀ i, 0 < d.2 i := by
  have hg : (Aᵀ * A).PosDef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact PosDef.conjTranspose_mul_self A ha
  have hd : Continuous fun d : Space ι r => (d.1ᵀ * d.1).det :=
    (continuous_fst.matrix_transpose.matrix_mul continuous_fst).matrix_det
  have hv : ∀ᶠ d : Space ι r in 𝓝 (A,w), ∀ i, 0 < d.2 i := by
    rw [Filter.eventually_all]
    intro i
    exact (show Continuous fun d : Space ι r => d.2 i from
      (continuous_apply i).comp continuous_snd).continuousAt.eventually (lt_mem_nhds (hw i))
  filter_upwards [hv,hd.continuousAt.eventually (lt_mem_nhds
    (show 0 < ((A,w).1ᵀ * (A,w).1).det from hg.det_pos))] with d hw' hp
  have hf := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hp.ne'))
  refine ⟨fun x y he => hf ?_,hw'⟩
  rw [← mulVec_mulVec,← mulVec_mulVec,he]


theorem miss {S : Finset ι} (hf : ¬ Wins A w S) :
    ∀ᶠ d : Space ι r in 𝓝 (A,w), loss d.1 d.2 S := by
  unfold Wins at hf
  push Not at hf
  obtain ⟨x,hx⟩ := hf
  have h : gap A w S x < 0 := sub_neg.mpr hx
  have hg : Continuous fun d : Space ι r => gap d.1 d.2 S x := by
    unfold gap cost
    simp only [mulVec,dotProduct]
    fun_prop
  filter_upwards [hg.continuousAt.eventually (gt_mem_nhds h)] with d hd
  exact ⟨x,fun he => h.ne (he ▸ gap_zero _ _ _),hd.le⟩

theorem restrict_area (T : Finset (Finset ι)) (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) :
    ∀ᶠ d : Space ι r in 𝓝 (A,w), blocked (active T (A,w)) d → blocked T d := by
  have ht : ∀ᶠ d : Space ι r in 𝓝 (A,w), ∀ S, ¬ Wins A w S → loss d.1 d.2 S := by
    rw [Filter.eventually_all]
    intro S
    by_cases hi : Wins A w S
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    exact (miss hi).mono fun _ he _ => he
  filter_upwards [ht] with d hd h S hS
  by_cases hi : Wins A w S
  · exact h S (mem_filter.mpr ⟨hS,hi⟩)
  exact hd S hi

theorem at_active (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (hb : Zone r w) (hr : ∀ S ∈ T, S.card = r) (ho : blocked T (A,w))
    (hf : ∀ᶠ d : Space ι r in 𝓝 (A,w), blocked T d → (∑ i, w i) ≤ ∑ i, d.2 i) :
    Local (active T (A,w)) A w := by
  refine ⟨ha,hw,hb,fun S h => hr S (mem_filter.mp h).1,fun _ h =>
    (mem_filter.mp h).2,fun S h => ho S (mem_filter.mp h).1,?_⟩
  filter_upwards [hf,restrict_area T A w] with _ h k hh
  exact h (k hh)

theorem Few.protected (hm : Few T A w) :
    ∀ᶠ d : Space ι r in 𝓝 (A,w), blocked T d → (∑ i, d.2 i) ≤ ∑ i, w i →
      ((∑ i, d.2 i) = ∑ i, w i) ∧ ∀ S ∈ T, Wins d.1 d.2 S := by
  filter_upwards [regular hm.full hm.pos,eventually_eventually_nhds.mpr hm.fence,
    hm.budget.near A] with d h h' hz ho ht
  have he := le_antisymm ht (h'.self_of_nhds ho)
  have hi : Local (active T d) d.1 d.2 := at_active h.1 h.2 hz hm.rank ho
    (h'.mono (fun _ k hk => he.le.trans (k hk)))
  have eq := eq_of_subset_of_card_le (filter_subset (fun S => Wins d.1 d.2 S) T)
    (hm.least _ _ _ hi)
  exact ⟨he,fun S hs => hi.tight S (by rw [← eq] at hs; exact hs)⟩

end RA18.Weight.Excess
