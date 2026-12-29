module

public import LogRank.RankDesignUpdate
public import Mathlib.Topology.Instances.Matrix

/-! A determinant-maximizing distribution on the actual columns bounds
every leverage score simultaneously, including columns outside its support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RankDesign

open Finset Matrix
open scoped Classical
variable {X Y I : Type} [Fintype Y]

private def simplex (Y : Type) [Fintype Y] : Set (Y → ℝ) :=
  {p | (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1}

private theorem compact (Y : Type) [Fintype Y] : IsCompact (simplex Y) := by
  have he : simplex Y = Set.Icc 0 1 ∩ {p | (∑ y, p y) = 1} := by
    ext p
    constructor
    · intro hp
      refine ⟨⟨hp.1,fun y => ?_⟩,hp.2⟩
      exact (single_le_sum (f := p) (fun z _ => hp.1 z) (mem_univ y)).trans_eq hp.2
    exact fun hp => ⟨hp.1.1,hp.2⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_eq
    (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

def cov (B : Y → I → ℝ) (p : Y → ℝ) : Matrix I I ℝ :=
  ∑ y, p y • vecMulVec (B y) (B y)

private theorem add_column (B : Y → I → ℝ) {p : Y → ℝ} (hp : p ∈ simplex Y)
    (y : Y) {t : ℝ} (ht : 0 < t) :
    ∃ q ∈ simplex Y, cov B p + t • vecMulVec (B y) (B y) = (1+t) • cov B q := by
  let q : Y → ℝ := fun z => (p z + if z = y then t else 0) / (1+t)
  have h : 0 < 1+t := by positivity
  refine ⟨q,⟨fun z => div_nonneg (add_nonneg (hp.1 z) (by split <;> positivity)) h.le,?_⟩,?_⟩
  · unfold q
    rw [← Finset.sum_div,sum_add_distrib,hp.2]
    simp [h.ne']
  unfold cov q
  rw [Finset.smul_sum]
  simp only [smul_smul,mul_div_cancel₀ _ h.ne',add_smul,sum_add_distrib,ite_smul,zero_smul]
  simp

variable [Fintype I] {f : X → Y → Bool} {a : X → I → ℝ} {B : Y → I → ℝ} {k : ℕ}

theorem cov_pair (B : Y → I → ℝ) (p : Y → ℝ) (v w : I → ℝ) :
    v ⬝ᵥ (cov B p *ᵥ w) = ∑ y, p y * ((v ⬝ᵥ B y) * (B y ⬝ᵥ w)) := by
  have hop (s t : ℝ) : MulOpposite.op s • t = t*s := rfl
  simp only [cov,Matrix.sum_mulVec,dotProduct_sum,smul_mulVec,vecMulVec_mulVec,
    dotProduct_smul,hop,smul_eq_mul]

private theorem uniform (H : BlockMoment.Chart f a B k) :
    cov B (fun _ => (Fintype.card Y : ℝ)⁻¹) = 1 := by
  ext i j
  have hi := H.iso (Pi.single i 1) (Pi.single j 1)
  simp only [PairLaw.as_sum,single_dotProduct,one_mul,Pi.single_apply] at hi
  simp only [cov,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    ← Finset.mul_sum,Matrix.one_apply]
  rw [mul_comm,← div_eq_mul_inv]
  exact hi

theorem optimal [Nonempty Y] (H : BlockMoment.Chart f a B k) :
    ∃ p : Y → ℝ, (∑ y, p y) = 1 ∧ (cov B p).PosSemidef ∧ 0 < (cov B p).det ∧
      ∀ y, B y ⬝ᵥ ((cov B p)⁻¹ *ᵥ B y) ≤ Fintype.card I := by
  have hu : (fun _ => (Fintype.card Y : ℝ)⁻¹) ∈ simplex Y := by
    refine ⟨fun _ => by positivity,?_⟩
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  have hc : Continuous (cov B) :=
    continuous_finsetSum _ fun y _ => (continuous_apply y).smul continuous_const
  obtain ⟨p,hp,hm⟩ := (compact Y).exists_isMaxOn ⟨_,hu⟩ hc.matrix_det.continuousOn
  have hd : (cov B (fun _ => (Fintype.card Y : ℝ)⁻¹)).det ≤ (cov B p).det := hm hu
  rw [uniform H,det_one] at hd
  have hpos := lt_of_lt_of_le zero_lt_one hd
  refine ⟨p,hp.2,?_,hpos,fun y => leverage hpos (B y) ?_⟩
  · refine posSemidef_sum _ fun y _ => PosSemidef.smul ?_ (hp.1 y)
    simpa using posSemidef_vecMulVec_self_star (B y)
  intro t ht
  obtain ⟨q,hq,he⟩ := add_column B hp y ht
  rw [he,det_smul,det_smul]
  exact mul_le_mul_of_nonneg_left (hm hq) (by positivity)

end LogRank.RankDesign
