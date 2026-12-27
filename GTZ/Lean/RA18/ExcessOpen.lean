module

public import RA18.ExcessNear
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The valid data form an open set. Strict winners lie inside the weak winning region. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

def Domain (ι : Type) [Fintype ι] (r : ℕ) (t : ℝ) : Set (Space ι r) :=
  {d | Function.Injective d.1.mulVec ∧ (∀ i, 0 < d.2 i) ∧ (∑ i, d.2 i) < t}

def Region (r : ℕ) (S : Finset ι) : Set (Space ι r) :=
  {d | Wins d.1 d.2 S}

theorem open_domain (t : ℝ) : IsOpen (Domain ι r t) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨B,v⟩ ⟨ha,hw,hb⟩
  have h : Continuous (fun d : Space ι r => ∑ i, d.2 i) := by fun_prop
  filter_upwards [regular ha hw,h.continuousAt.eventually (gt_mem_nhds hb)] with d hd h'
  exact ⟨hd.1,hd.2,h'⟩

theorem closed_region (S : Finset ι) : IsClosed (Region r S) := by
  unfold Region Wins
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_le ?_ ?_
  all_goals
    simp only [mulVec,dotProduct]
    fun_prop

theorem region_has (S : Finset ι) : (Region r S).Nonempty :=
  ⟨(0,0),by intro x; simp⟩

theorem loss_closed (r : ℕ) (S : Finset ι) :
    IsClosed {d : Space ι r | loss d.1 d.2 S} := by
  let V := Metric.sphere (0 : Fin r → ℝ) 1
  have : CompactSpace ↥V := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let X := Space ι r
  let C := {p : X × ↥V | gap p.1.1 p.1.2 S p.2.val ≤ 0}
  have hc : IsClosed C := by
    have hg (i : ι) : Continuous fun p : X × ↥V => ((p.1.1 *ᵥ p.2.val) i)^2 := by
      have hv : Continuous fun p : X × ↥V => p.2.val :=
        continuous_subtypeVal.comp continuous_snd
      have hu : Continuous fun p : X × ↥V => p.1.1 := continuous_fst.fst
      exact ((continuous_apply i).comp (hu.matrix_mulVec hv)).pow 2
    exact isClosed_le ((continuous_finsetSum S (fun i _ => hg i)).sub
      (continuous_finsetSum univ fun i _ =>
        (((continuous_apply i).comp continuous_fst.snd).mul (hg i)))) continuous_const
  have he : {d : Space ι r | loss d.1 d.2 S} = Prod.fst '' C := by
    ext d
    constructor
    · rintro ⟨x,hx,hg⟩
      let a := ‖x‖⁻¹
      have hv : a • x ∈ V := by
        rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg
          (inv_nonneg.mpr (norm_nonneg _))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)
      refine ⟨(d,⟨a • x,hv⟩),?_,rfl⟩
      change gap d.1 d.2 S (a • x) ≤ 0
      refine le_trans (le_of_eq ?_) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hg)
      rw [Joint.gap_as_sum,Joint.gap_as_sum,mul_sum,mulVec_smul]
      exact sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul];ring
    rintro ⟨⟨d,⟨x,hx⟩⟩,hg,rfl⟩
    exact ⟨x,fun h => by rw [Metric.mem_sphere,h,dist_self] at hx; exact zero_ne_one hx,hg⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hc

theorem interior_of_strict (S : Finset ι) (h : ¬ loss A w S) :
    (A,w) ∈ interior (Region r S) := by
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((loss_closed r S).isOpen_compl.mem_nhds h) ?_)
  intro d hd x
  by_contra! hh
  have hv : gap d.1 d.2 S x < 0 := sub_neg.mpr hh
  exact hd ⟨x,fun he => hv.ne (he ▸ gap_zero _ _ _),hv.le⟩

end RA18.Weight.Excess
