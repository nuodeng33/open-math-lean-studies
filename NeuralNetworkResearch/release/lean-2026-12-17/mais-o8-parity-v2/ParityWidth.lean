import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal

/-! Appendix C: a geometric substitute for the BV estimate.
Use the sum of the two projected lengths, also for degenerate polygons.
A short section meets at most N branch cells; on a longer section,
charge the full (finite) alphabet to its length. -/
noncomputable section
namespace MAIS.CoinLine.Parity.PolySize
open scoped Classical

abbrev Point := ℝ × ℝ
variable {ι : Type} [Fintype ι] {U : ι → Set Point} {P : Set Point} {ρ N : ℝ}

def fits (ρ : ℝ) (A : Set Point) := ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ ρ
def touches (U : ι → Set Point) (A : Set Point) :=
  ∑ i, if (A ∩ U i).Nonempty then (1:ℝ) else 0
def localCount (U : ι → Set Point) (ρ N : ℝ) :=
  ∀ A, fits ρ A → touches U A ≤ N
def slice (P : Set Point) (x : ℝ) := {y : ℝ | (x,y) ∈ P}
def width (P : Set Point) := volume.real (Prod.fst '' P) + volume.real (Prod.snd '' P)

theorem slice_closed (hP : IsCompact P) (x : ℝ) : IsClosed (slice P x) :=
  hP.isClosed.preimage (continuous_const.prodMk continuous_id)

theorem slice_compact (hP : IsCompact P) (x : ℝ) : IsCompact (slice P x) :=
  (hP.image continuous_snd).of_isClosed_subset (slice_closed hP x)
    fun y hy => ⟨(x,y),hy,rfl⟩

theorem slice_convex (h : Convex ℝ P) (x : ℝ) : Convex ℝ (slice P x) := by
  intro y hy z hz a b ha hb hab
  have hp := h (show (x,y) ∈ P from hy) (show (x,z) ∈ P from hz) ha hb hab
  change (a*x + b*x, a*y + b*z) ∈ P at hp
  rw [←add_mul,hab,one_mul] at hp
  exact hp

theorem segment_le {I : Set ℝ} (hi : IsCompact I) (hc : Convex ℝ I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : dist x y ≤ volume.real I := by
  rw [Real.dist_eq,abs_le]
  have hl := measureReal_mono (μ:=volume) (hc.ordConnected.out hx hy) hi.measure_lt_top.ne
  have hu := measureReal_mono (μ:=volume) (hc.ordConnected.out hy hx) hi.measure_lt_top.ne
  rw [Real.volume_real_Icc] at hl hu
  exact ⟨by linarith [le_max_left (y-x) 0],(le_max_left _ _).trans hu⟩

theorem section_count (hP : IsCompact P) (h : Convex ℝ P) (hr : 0 < ρ)
    (hN : 0 ≤ N) (hm : localCount U ρ N) (x : ℝ) :
    (∑ i, (Prod.fst '' (P ∩ U i)).indicator (1:ℝ → ℝ) x) ≤
    N * (Prod.fst '' P).indicator (1:ℝ → ℝ) x +
      ((Fintype.card ι:ℝ)/ρ) * volume.real (slice P x) := by
  have hn : 0 ≤ ((Fintype.card ι:ℝ)/ρ) * volume.real (slice P x) := by positivity
  by_cases hx : x ∈ Prod.fst '' P
  · rw [indicator_of_mem hx,Pi.one_apply,mul_one]
    by_cases hs : volume.real (slice P x) ≤ ρ
    · let A := {q : Point | q ∈ P ∧ q.1=x}
      have hd : fits ρ A := by
        rintro ⟨u,y⟩ ⟨hy,rfl⟩ ⟨v,z⟩ ⟨hz,hz'⟩
        change v = u at hz'
        subst v
        rw [Prod.dist_eq,dist_self]
        exact max_le hr.le ((segment_le (slice_compact hP u) (slice_convex h u) hy hz).trans hs)
      refine le_trans ?_ ((hm A hd).trans (le_add_of_nonneg_right hn))
      unfold touches
      refine sum_le_sum fun i _ => ?_
      rw [Set.indicator_apply,Pi.one_apply]
      have hiff : x ∈ Prod.fst '' (P ∩ U i) ↔ (A ∩ U i).Nonempty :=
        ⟨fun ⟨q,hq,hx⟩ => ⟨q,⟨hq.1,hx⟩,hq.2⟩,fun ⟨q,hq,hu⟩ => ⟨q,⟨hq.1,hu⟩,hq.2⟩⟩
      simp [hiff]
    · have hi : (∑ i, (Prod.fst '' (P ∩ U i)).indicator (1:ℝ → ℝ) x) ≤
          ∑ _i : ι, (1:ℝ) := by
        refine sum_le_sum fun i _ => ?_
        rw [Set.indicator_apply,Pi.one_apply]
        split <;> simp
      simp only [sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hi
      refine hi.trans (le_add_of_nonneg_of_le hN ?_)
      calc
        _ = (Fintype.card ι:ℝ)/ρ*ρ := (div_mul_cancel₀ _ hr.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hs) (by positivity)
  · have hxi (i : ι) : x ∉ Prod.fst '' (P ∩ U i) := fun ht =>
      hx (Set.image_mono inter_subset_left ht)
    simp only [indicator_of_notMem hx,indicator_of_notMem (hxi _),mul_zero,sum_const_zero,zero_add]
    exact hn

end MAIS.CoinLine.Parity.PolySize
