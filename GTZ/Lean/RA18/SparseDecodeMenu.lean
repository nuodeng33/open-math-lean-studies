module

public import RA18.SparseDecodeLaw
public import RA18.SparseDecodeProjection
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A minimum obstruction is recovered uniquely by a convex problem on a small menu. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Decoder
open Matrix Finset Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset ι} {U : Matrix ι (Fin r) ℝ}
    {f c : ι → ℝ}


/-- The constraints concern just the given selections. -/
def Feasible (U : Matrix ι (Fin r) ℝ) (T : Finset (Finset ι)) (w : ι → ℝ) : Prop :=
  ∀ S ∈ T, Allows U S w

/-- The total sum is maximized here, although the obstruction minimizes it. -/
def Best (U : Matrix ι (Fin r) ℝ) (T : Finset (Finset ι)) (w : ι → ℝ) : Prop :=
  Feasible U T w ∧ ∀ v, Feasible U T v → (∑ i, w i) ≤ ∑ i, v i → v = w

theorem convex {T : Finset (Finset ι)} {u v : ι → ℝ}
    (hu : Feasible U T u) (hv : Feasible U T v)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Feasible U T (a • u + b • v) :=
  fun S h => allows_combo (hu S h) (hv S h) a b ha hb hab

variable (Q : Law A w)
variable {J : Finset (Tests A w)} {p : Tests A w → ℝ}

theorem recovered (hp : ∀ T ∈ J, 0 < p T)
    (hs : ∀ i, ∑ T ∈ J, p T * paid Q T i ^ 2 = 1) :
    Best (scaled A w) (J.image Subtype.val) w := by
  have ha : Feasible (scaled A w) (J.image Subtype.val) w := by
    intro S h
    obtain ⟨T,_,rfl⟩ := mem_image.mp h
    obtain ⟨hc,hg⟩ := mem_tight.mp T.property
    exact allows Q.hm.full Q.hm.pos hc hg
  refine ⟨ha,?_⟩
  intro v hv he
  let d := fun T => ∑ i, (w i - v i) * paid Q T i ^ 2
  have hn (T) (ht : T ∈ J) : 0 ≤ d T := by
    have hh := hv T.val (mem_image_of_mem _ ht) _ _ (support Q T) (orthogonal Q T)
    simp only [d,sub_mul,sum_sub_distrib,same_energy]
    exact sub_nonneg.mpr hh
  have htot : (∑ T ∈ J, p T * d T) = (∑ i, w i) - ∑ i, v i := by
    simp only [d,mul_sum]
    rw [sum_comm,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show (∑ T ∈ J, p T * ((w i-v i)*paid Q T i^2)) =
        (w i-v i) * (∑ T ∈ J, p T * paid Q T i^2) by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring,
      hs,mul_one]
  have hnon (T) (ht : T ∈ J) : 0 ≤ p T * d T := mul_nonneg (hp T ht).le (hn T ht)
  have hz : (∑ T ∈ J, p T * d T) = 0 :=
    le_antisymm (htot.trans_le (sub_nonpos.mpr he)) (sum_nonneg hnon)
  funext i
  obtain ⟨T,ht,hi⟩ : ∃ T ∈ J, paid Q T i ≠ 0 := by
    by_contra! h
    have ho : (∑ T ∈ J, p T * paid Q T i ^ 2) = 0 :=
      sum_eq_zero fun T ht => by simp [h T ht]
    exact zero_ne_one (ho.symm.trans (hs i))
  have h₀ : d T = 0 := (mul_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg hnon).mp hz T ht)).resolve_left (hp T ht).ne'
  simp only [d,sub_mul,sum_sub_distrib,same_energy] at h₀
  have hmem : T.val ∈ J.image Subtype.val := mem_image_of_mem _ ht
  have hm : i ∈ T.val := Classical.byContradiction fun hh => hi (support Q T i hh)
  have h₁ := equality (hv T.val hmem) (support Q T) (orthogonal Q T)
    (sub_eq_zero.mp h₀).symm hm
  have h₂ := equality (ha T.val hmem) (support Q T) (orthogonal Q T)
    (same_energy Q T) hm
  exact mul_right_cancel₀ hi (h₁.trans h₂.symm)

theorem small_menu (hm : Minimum A w) :
    ∃ T : Finset (Finset ι), T ⊆ tightSets A w ∧ T.card ≤ Fintype.card ι ∧
       Best (scaled A w) T w := by
  obtain ⟨R⟩ := exists_law hm
  obtain ⟨L,u,hc,hp,hs⟩ := sparse_law R
  refine ⟨L.image Subtype.val,?_,card_image_le.trans hc,recovered R hp hs⟩
  intro S h
  obtain ⟨T,_,rfl⟩ := mem_image.mp h
  exact T.property

end RA18.Weight.Decoder
