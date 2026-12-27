module

public import RA18.SparseSaturatedKernel
public import RA18.ComplementRank
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict rank addition at any extremal contact. In rank three every nonsimple contact has spanning exterior. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Saturated
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {U : Frame r m} {w : ι → ℝ} {I : Finset ι}

variable [DecidableEq ι]

theorem witnesses (hm : Minimum A w) (hr : 2 ≤ r) (ht : ∑ i, w i < 1)
    (hs : ∀ k, 1 ≤ k → k < r → Weighted k)
    (hc : I.card = r) (hi : Wins A w I) :
    ∃ (m : ℕ) (U : Frame r m), 1 ≤ m ∧ m < r ∧
      (slack A w I).rank + m = r ∧ m < (cut A Iᶜ).rank ∧
      Function.Injective U.mulVec ∧ ∀ x, gap A w I x = 0 ↔ ∃ z, U *ᵥ z = x := by
  obtain ⟨m,U,hk,hu,hz⟩ := coordinates hi
  have hp : 1 ≤ m := by
    by_contra! hn
    obtain ⟨x,hx,hg⟩ := hm.lost I hc
    obtain ⟨z,rfl⟩ := (hz x).mp (le_antisymm hg (sub_nonneg.mpr (hi x)))
    have he : z = 0 := by funext i;exact False.elim (by have := i.isLt;omega)
    exact hx (by rw [he,mulVec_zero])
  have hl : m < r := by
    by_contra! hn
    have he : m = r := by omega
    subst m
    have hf := mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp hu)
    exact not_flat hm hr hc hi (fun x => (hz x).mpr (hf x))
  have hb := rank_lt hp (hs m hp hl) hm.full hm.pos ht hm.lost hc hi hu
    (fun z => (hz _).mpr ⟨z,rfl⟩)
  exact ⟨m,U,hp,hl,hk,hb,hu,hz⟩

theorem rank_bound {n : ℕ} {B : Frame n r} {v : Fin n → ℝ} {J : Finset (Fin n)}
    (he : Extremal B v) (hc : J.card = r) (hi : Wins B v J) :
    r < (slack B v J).rank + (cut B Jᶜ).rank := by
  obtain ⟨m,_,_,_,hk,hb,_⟩ := witnesses he.minimum (by have := he.rank;omega)
    he.budget he.smaller hc hi
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem full_rank (hr : r ≤ A.rank) : Function.Injective A.mulVec := by
  have hg := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,Module.finrank_pi,Fintype.card_fin] at hg
  have he : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp he)

theorem rank_one_spans {n : ℕ} {B : Frame n r} {v : Fin n → ℝ} {J : Finset (Fin n)}
    (he : Extremal B v) (hc : J.card = r) (hi : Wins B v J)
    (hk : (slack B v J).rank ≤ 1) : Function.Injective (cut B Jᶜ).mulVec :=
  full_rank (by have := rank_bound he hc hi;omega)

omit [DecidableEq ι] in
theorem line {C : Frame r 1} (hm : Minimum A w) (hc : I.card = r) (hi : Wins A w I)
    (hz : ∀ x, gap A w I x = 0 ↔ ∃ z, C *ᵥ z = x) : ∃ i, Effective A w I i := by
  obtain ⟨x,hx,hg⟩ := hm.lost I hc
  have he := le_antisymm hg (sub_nonneg.mpr (hi x))
  obtain ⟨z,hz'⟩ := (hz x).mp he
  have hv : ∃ i ∈ I, (A *ᵥ x) i ≠ 0 := by
    by_contra! hn
    have hp := (cost_pos hm.full hm.pos hx).trans_le (hi x)
    exact hp.ne' (sum_eq_zero (fun i hi => sq_eq_zero_iff.mpr (hn i hi)))
  obtain ⟨i,hI,hin⟩ := hv
  refine ⟨i,hc,hI,fun y => sub_nonneg.mpr (hi y),⟨x,hx,he⟩,?_⟩
  intro y hy hγ
  obtain ⟨u,rfl⟩ := (hz y).mp hγ
  have fact (v : Fin 1 → ℝ) : C *ᵥ v = v 0 • (C *ᵥ 1) := by
    rw [← mulVec_smul]
    congr 1
    funext j
    rw [Subsingleton.elim j 0,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  rw [← hz',fact,mulVec_smul,Pi.smul_apply,smul_eq_mul] at hin
  rw [fact,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (fun h => hy (by rw [fact,h,zero_smul]))
    (right_ne_zero_of_mul hin)

theorem three {B : Matrix ι (Fin 3) ℝ} (hm : Minimum B w) (ht : ∑ i, w i < 1)
    (hc : I.card = 3) (hi : Wins B w I) :
    (∃ i, Effective B w I i) ∨
    ((slack B w I).rank = 1 ∧ Function.Injective (cut B Iᶜ).mulVec) := by
  have hs : ∀ k, 1 ≤ k → k < 3 → Weighted k := by
    intro k hk hk'
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · exact weighted_one
    exact weighted_two
  obtain ⟨m,U,hp,hl,hk,hb,_,hz⟩ := witnesses hm (by omega) ht hs hc hi
  rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl
  · exact Or.inl (line hm hc hi hz)
  exact Or.inr ⟨by omega,full_rank (by omega)⟩

end RA18.Weight.Saturated
