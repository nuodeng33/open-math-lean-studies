module

public import RA18.SparseSplitForm
import Mathlib.Tactic.Linarith

/-! A strict restriction of an indefinite slack. If a winning set
introduces just one row into J, the slack of J is nonnegative when
that row vanishes. An effective exchange at a missing label forces
strict positivity on the same hyperplane. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {J T R : Finset ι}
    {i j k : ι} {x : Fin r → ℝ}

namespace Index

private theorem difference (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ)
    (J T : Finset ι) (x : Fin r → ℝ) :
    gap A w T x + ∑ j ∈ J \ T, ((A *ᵥ x) j)^2 =
      gap A w J x + ∑ j ∈ T \ J, ((A *ᵥ x) j)^2 := by
  have he := congrArg (fun S : Finset ι => ∑ j ∈ S, ((A *ᵥ x) j)^2)
    (union_sdiff_symm (s := J) (t := T))
  simp only [sum_union disjoint_sdiff] at he
  unfold gap
  linarith only [he]

omit [Fintype ι] in
private theorem zeros (hs : T ⊆ insert i J) (hx : (A *ᵥ x) i = 0) :
    ∀ j ∈ T \ J, (A *ᵥ x) j = 0 := by
  intro j hj
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hj
  rwa [(mem_insert.mp (hs ht)).resolve_right hn]

theorem restricted (ht : Wins A w T) (hs : T ⊆ insert i J) (hx : (A *ᵥ x) i = 0) :
    0 ≤ gap A w T x ∧ gap A w T x ≤ gap A w J x := by
  refine ⟨sub_nonneg.mpr (ht x),?_⟩
  have he := difference A w J T x
  have hz : (∑ j ∈ T \ J, ((A *ᵥ x) j)^2) = 0 :=
    sum_eq_zero fun j hj => by rw [zeros hs hx j hj]; norm_num
  rw [hz,add_zero] at he
  exact le_of_le_of_eq (le_add_of_nonneg_right
    (sum_nonneg fun j _ => sq_nonneg ((A *ᵥ x) j))) he

private theorem flat (ht : Wins A w T) (hs : T ⊆ insert i J)
    (hx : (A *ᵥ x) i = 0) (hg : gap A w J x = 0) :
    (∀ j ∈ J \ T, (A *ᵥ x) j = 0) ∧
    ∀ (y : Fin r → ℝ) (t : ℝ), gap A w J (y+t • x) = gap A w J y := by
  obtain ⟨hp,hle⟩ := restricted ht hs hx
  have hz := le_antisymm (hle.trans hg.le) hp
  have h0 := zeros hs hx
  have h1 : ∀ j ∈ J \ T, (A *ᵥ x) j = 0 := by
    have he := difference A w J T x
    have hh : (∑ j ∈ T \ J, ((A *ᵥ x) j)^2) = 0 :=
      sum_eq_zero fun j hj => by rw [h0 j hj]; norm_num
    rw [hz,hg,hh,zero_add,zero_add] at he
    intro j hj
    exact sq_eq_zero_iff.mp (sum_eq_zero_iff_of_nonneg (fun a _ =>
      sq_nonneg ((A *ᵥ x) a)) |>.mp he j hj)
  refine ⟨h1,fun y t => ?_⟩
  have hv (S : Finset ι) (ha : ∀ j ∈ S, (A *ᵥ x) j = 0) :
      (∑ j ∈ S, ((A *ᵥ (y+t • x)) j)^2) = ∑ j ∈ S, ((A *ᵥ y) j)^2 :=
    sum_congr rfl fun j hj => by
      rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,ha j hj,smul_zero,add_zero]
  have he := difference A w J T (y+t • x)
  rw [hv _ h0,hv _ h1,gap_translate (fun q => sub_nonneg.mpr (ht q)) hz] at he
  exact add_right_cancel (he.symm.trans (difference A w J T y))

/-- No simplicity or genericity of T is required. The second exchange
must detect one label of J omitted by T. -/
theorem positive (hJ : ¬ Wins A w J) (ht : Wins A w T) (hs : T ⊆ insert i J)
    (hj : j ∈ J) (hn : j ∉ T) (he : Effective A w R j) (hr : R ⊆ insert k J)
    (hx : x ≠ 0) (hv : (A *ᵥ x) i = 0) : 0 < gap A w J x := by
  by_contra! hl
  obtain ⟨hp,hq⟩ := restricted ht hs hv
  have hz := le_antisymm hl (hp.trans hq)
  obtain ⟨hh,hf⟩ := flat ht hs hv hz
  have hR : Wins A w R := fun y => sub_nonneg.mp (he.psd y)
  by_cases hk : (A *ᵥ x) k = 0
  · obtain ⟨ha,hb⟩ := restricted hR hr hk
    exact he.detects x hx (le_antisymm (hb.trans hl) ha) (hh j (mem_sdiff.mpr ⟨hj,hn⟩))
  apply hJ
  intro y
  let t := -(A *ᵥ y) k / (A *ᵥ x) k
  have h0 : (A *ᵥ (y+t • x)) k = 0 := by
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      show t * (A *ᵥ x) k = -(A *ᵥ y) k from div_mul_cancel₀ _ hk,add_neg_cancel]
  obtain ⟨ha,hb⟩ := restricted hR hr h0
  exact sub_nonneg.mp ((ha.trans hb).trans (hf y t).le)

end Index
end RA18.Weight
