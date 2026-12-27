module

public import StructureCompetition.StableCore.CoreEquivalence

public import RA18.ExcessGame
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! All small menus fail on the interior of a common compact set, arbitrarily close to the given threshold. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open StructureCompetition
open scoped Classical Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {t : ℝ}

abbrev Menu (ι : Type) [Fintype ι] (r : ℕ) :=
  {T : Finset (Choice ι r) // T.card ≤ Fintype.card ι}

theorem defeat (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (hz : Zone r w) (ho : Obstructed A w)
    {V : Set (Space ι r)} (hv : V ∈ 𝓝 (A,w)) (T : Menu ι r) :
    ∃ d ∈ V, d ∈ Domain ι r (∑ i, w i) ∧ ∀ S ∈ T.val, d ∉ Region r S.val := by
  let U : Finset (Finset ι) := T.val.image Subtype.val
  have hc (S) (h : S ∈ U) : S.card = r := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    exact s.property
  obtain ⟨d,hv',hA,hw',ht,hg⟩ := escape ha hw hz hc (fun S h => ho S (hc S h))
    (card_image_le.trans T.property) hv
  exact ⟨d,hv',⟨hA,hw',ht⟩,fun S h => hg S.val (mem_image_of_mem _ h)⟩

def cutBall (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (b c : ℝ) :=
  Metric.closedBall (A,w) b ∩ {d : Space ι r | (∑ i, d.2 i) ≤ c}

theorem cutBall_compact (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (b c : ℝ) :
    IsCompact (cutBall A w b c) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_le (by fun_prop) continuous_const)

theorem belongs {b c : ℝ} {d : Space ι r} (hd : d ∈ Metric.ball (A,w) b)
    (ht : (∑ i, d.2 i) < c) : d ∈ interior (cutBall A w b c) := by
  rw [cutBall,interior_inter]
  refine ⟨interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hd,?_⟩
  exact interior_maximal
    (fun _ h => le_of_lt h) (isOpen_lt (show Continuous fun u : Space ι r => ∑ i, u.2 i by fun_prop)
      (continuous_const (y := c))) ht

theorem misses_anywhere (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (hz : Zone r w) (ho : Obstructed A w)
    {V : Set (Space ι r)} (hv : V ∈ 𝓝 (A,w)) :
    ∃ b > (0:ℝ), ∃ c < (∑ i, w i), cutBall A w b c ⊆ V ∩ Domain ι r (∑ i, w i) ∧
      misses (interior (cutBall A w b c)) (Fintype.card ι) := by
  obtain ⟨b,hb,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hv (show {d : Space ι r | Function.Injective d.1.mulVec ∧
      ∀ i, 0 < d.2 i} ∈ 𝓝 (A,w) from regular ha hw))
  choose g hg hd hf using defeat ha hw hz ho (Metric.ball_mem_nhds (A,w) hb)
  let f := fun T => ∑ i, (g T).2 i
  let E : Menu ι r := ⟨∅,by simp⟩
  obtain ⟨T,_,ht⟩ := exists_max_image univ f ⟨E,mem_univ _⟩
  obtain ⟨c,hc,hc'⟩ := exists_between (hd T).2.2
  refine ⟨b,hb,c,hc',?_,?_⟩
  · rintro d ⟨h,h'⟩
    obtain ⟨h₁,h₂,h₃⟩ := hs h
    exact ⟨h₁,h₂,h₃,lt_of_le_of_lt h' hc'⟩
  intro U hu
  let R : Menu ι r := ⟨U,hu⟩
  exact ⟨g R,belongs (hg R) ((ht R (mem_univ _)).trans_lt hc),hf R⟩

end RA18.Weight.Excess
