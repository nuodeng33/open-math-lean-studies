module

public import RA18.SparseDecodeMenu
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Row shears keeping every active constraint nonwinning at one common covariance. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Shear
open Matrix Finset Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A B : Matrix ι (Fin r) ℝ} {w v b : ι → ℝ} {h x : Fin r → ℝ} {S : Finset ι}

def move (A : Matrix ι (Fin r) ℝ) (b : ι → ℝ) (h : Fin r → ℝ) (t : ℝ) :=
  Matrix.of fun i j => A i j + t * b i * h j

omit [Fintype ι] in
theorem move_apply (A : Matrix ι (Fin r) ℝ) (b : ι → ℝ) (h : Fin r → ℝ)
    (t : ℝ) (x : Fin r → ℝ) (i : ι) :
    (move A b h t *ᵥ x) i = (A *ᵥ x) i + t * b i * (h ⬝ᵥ x) := by
  simp only [move,mulVec,dotProduct,of_apply,add_mul,sum_add_distrib,mul_assoc,mul_sum]

/-- Any achieved residual lower bound may be used. Interpolation
on the old basis is sufficient. The optimum can only be stronger. -/
def Control (A : Matrix ι (Fin r) ℝ) (w b : ι → ℝ) (S : Finset ι) (k : ℝ) : Prop :=
  ∃ z : Fin r → ℝ, k ≤ cost A w z - ∑ i ∈ S, ((A *ᵥ z) i - b i)^2

theorem interpolate (hc : S.card = r) (ha : Function.Injective A.mulVec)
    (hw : ∀ i, 0 < w i) (hg : Wins A w S) (b : ι → ℝ) :
    ∃ y, ∀ i ∈ S, (A *ᵥ y) i = b i := by
  let C := cut A S
  have hi : Function.Injective C.mulVecLin := by
    apply (injective_iff_map_eq_zero C.mulVecLin).mpr
    intro y hy
    by_contra hy'
    have hp := (cost_pos ha hw hy').trans_le (hg _)
    have he (i : ι) (hi : i ∈ S) : (A *ᵥ y) i = 0 := congrFun hy ⟨i,hi⟩
    rw [sum_eq_zero (fun i hi => by rw [he i hi,zero_pow (by decide : 2 ≠ 0)])] at hp
    exact lt_irrefl _ hp
  have hs : Function.Surjective C.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe,hc])).mp hi
  obtain ⟨y,hy⟩ := hs (fun i => b i.val)
  exact ⟨y,fun i hi => congrFun hy ⟨i,hi⟩⟩

theorem floor (hm : Minimum A w) (hs : S ∈ tightSets A w)
    {k : ℝ} (hk : k ≤ ∑ i ∈ S, w i * b i ^ 2) : Control A w b S k := by
  obtain ⟨hc,hg⟩ := mem_tight.mp hs
  obtain ⟨z,hz⟩ := interpolate hc hm.full hm.pos hg b
  refine ⟨z,?_⟩
  rw [sum_eq_zero (fun i hi => by rw [hz i hi,sub_self,zero_pow (by decide : 2 ≠ 0)]),sub_zero]
  refine hk.trans <| le_trans (le_of_eq ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => mul_nonneg (hm.pos i).le (sq_nonneg ((A *ᵥ z) i))))
  exact sum_congr rfl fun i hi => by rw [hz i hi]

theorem keeps {k : ℝ} (hg : Wins A w S) (hx : x ≠ 0) (hz : gap A w S x = 0)
    (ho : h ⬝ᵥ x = 0 ∨ ((∑ i ∈ S, b i * (A *ᵥ x) i) = 0 ∧ Control A w b S k))
    (t : ℝ) :
    ∃ y, y ≠ 0 ∧ ∑ i ∈ S, ((move A b h t *ᵥ y) i)^2 ≤ cost A w y - t ^ 2 * k * (h ⬝ᵥ y) ^ 2 := by
  by_cases he : h ⬝ᵥ x = 0
  · refine ⟨x,hx,?_⟩
    simp only [move_apply,he,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]
    exact (sub_eq_zero.mp hz).le
  obtain ⟨hm,z,hz'⟩ := ho.resolve_left he
  let a := t * (h ⬝ᵥ x)
  let c := 1+t*(h ⬝ᵥ z)
  let y := (-a) • z + c • x
  have hy : h ⬝ᵥ y = h ⬝ᵥ x := by
    simp only [y,c,a,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring
  have hn : y ≠ 0 := fun h0 => he (by rw [← hy,h0,dotProduct_zero])
  refine ⟨y,hn,?_⟩
  have h₁ : gap A w S y = a^2 * gap A w S z := by
    rw [show y = (-a) • z + c • x from rfl,gap_translate (fun u => sub_nonneg.mpr (hg u)) hz]
    simp only [gap,cost,mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_pow,neg_sq,
      mul_sub,mul_sum,mul_left_comm (w _) (a^2)]
  have h₂ : (∑ i ∈ S, ((move A b h t *ᵥ y) i)^2) - (∑ i ∈ S, ((A *ᵥ y) i)^2) =
      2*a*c*(∑ i ∈ S, b i * (A *ᵥ x) i) + a^2 * ((∑ i ∈ S, ((A *ᵥ z) i - b i)^2) -
      ∑ i ∈ S, ((A *ᵥ z) i)^2) := by
    rw [mul_sub,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [move_apply,hy,show y = (-a) • z + c • x from rfl,mulVec_add,mulVec_smul,mulVec_smul]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,a]
    ring
  rw [hm] at h₂
  rw [hy,show t^2*k*(h ⬝ᵥ x)^2 = a^2*k by unfold a;ring]
  unfold gap at h₁
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hz' (sq_nonneg a)]

end RA18.Weight.Shear
