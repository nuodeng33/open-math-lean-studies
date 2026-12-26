module

public import RA18.LinkCount
public import RA18.ContactMenu
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Option

/-! Equivalence of weak coverage on the sphere and strict coverage
outside it for any fixed menu of available completions. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open Filter Topology
open scoped Classical
namespace Link

open StructureCompetition

def cap (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (T : Ready A w) :
    Set (EuclideanSpace ℝ (Fin r)) :=
  {b | ∀ x, 0 ≤ gap A w T.val x + (WithLp.ofLp b ⬝ᵥ x)^2}

def Covers (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (U : Finset (Ready A w)) :=
  Metric.sphere 0 1 ⊆ ⋃ T ∈ U, cap A w T

theorem cap_closed (T : Ready A w) : IsClosed (cap A w T) := by
  have he : cap A w T = ⋂ x, {b : EuclideanSpace ℝ (Fin r) |
      0 ≤ gap A w T.val x + (WithLp.ofLp b ⬝ᵥ x)^2} := by ext; simp [cap]
  rw [he]
  refine isClosed_iInter fun x => isClosed_le continuous_const ?_
  unfold dotProduct
  fun_prop

theorem cap_nonempty (T : Ready A w) : (cap A w T).Nonempty := by
  obtain ⟨c,hc⟩ := T.property.2
  refine ⟨WithLp.toLp 2 c,fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx,gap_zero]
  exact (hc _ hx).le

theorem all_fill (hm : Minimum A w) (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1) :
    Fills A w univ := by
  intro c hc
  obtain ⟨S,hs,hq⟩ := outside hm hi hn hu hc
  exact ⟨⟨S,hs,c,hq⟩,mem_univ _,hq⟩

variable {U : Finset (Ready A w)}

theorem weak_cover (hf : Fills A w U) : Covers A w U := by
  intro b hb
  rw [Metric.mem_sphere,dist_zero_right] at hb
  have hs : sq (WithLp.ofLp b) = 1 := by
    have hz := norm_coord (WithLp.ofLp b)
    rw [WithLp.toLp_ofLp] at hz
    rw [← Real.sq_sqrt (sq_nonnegative _),← hz,hb,one_pow]
  have hh : WithLp.ofLp b ≠ 0 := fun h => one_ne_zero (hs.symm.trans ((sq_zero_iff _).mpr h))
  have hf' : ∃ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∃ T ∈ U, Serves A w T.val
      (WithLp.ofLp b+t • WithLp.ofLp b) :=
    (small_positive.mono fun _ ht => hf _ (outward hs hh
      (by rw [← sq_dot];exact sq_nonnegative _) ht)).frequently
  obtain ⟨T,hT⟩ := Filter.frequently_exists.mp hf'
  obtain ⟨_,hmem,_⟩ := hT.exists
  refine Set.mem_iUnion₂.mpr ⟨T,hmem,fun x => ?_⟩
  by_contra! hx
  have hx' : x ≠ 0 := by
    intro he
    rw [he,gap_zero,dotProduct_zero] at hx
    norm_num at hx
  have hc : Continuous fun u : ℝ =>
      gap A w T.val x + ((WithLp.ofLp b + u • WithLp.ofLp b) ⬝ᵥ x)^2 := by
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul]
    fun_prop
  obtain ⟨t,⟨_,he⟩,hz⟩ := (hT.and_eventually (negative_near hc (by simpa using hx))).exists
  exact (he x hx').not_ge hz.le

theorem strict_cover (hm : Minimum A w) (hc : Covers A w U) : Fills A w U := by
  intro c h
  let s := Real.sqrt (sq c)
  have hs : 1 < s := by simpa [s] using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) h
  have hs' : 0 < s := zero_lt_one.trans hs
  let b := s⁻¹ • c
  have hb : WithLp.toLp 2 b ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := by
    have he : WithLp.toLp 2 b = s⁻¹ • WithLp.toLp 2 c := rfl
    rw [Metric.mem_sphere,dist_zero_right,he,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs'),norm_coord]
    exact inv_mul_cancel₀ hs'.ne'
  obtain ⟨T,hT,hp⟩ := Set.mem_iUnion₂.mp (hc hb)
  change ∀ x, 0 ≤ gap A w T.val x + (b ⬝ᵥ x)^2 at hp
  refine ⟨T,hT,fun x hx => ?_⟩
  have he : c ⬝ᵥ x = s * (b ⬝ᵥ x) := by
    unfold b
    rw [smul_dotProduct,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hs'.ne',one_mul]
  rw [he,mul_pow]
  rcases (hp x).eq_or_lt with hz|hz
  · obtain ⟨u,hu⟩ := T.property.2
    have h₁ := sq_pos_of_ne_zero (detected hm T.property.1 hp hx hz.symm hu)
    have h₂ : 1 < s^2 := by nlinarith
    linarith only [hz,mul_lt_mul_of_pos_right h₂ h₁]
  · have h₂ : 1 ≤ s^2 := by nlinarith
    linarith only [hz,mul_le_mul_of_nonneg_right h₂ (sq_nonneg (b ⬝ᵥ x))]

end Link
end RA18.Weight
