module

public import RA18.SparseCrossConflict
public import RA18.SparseUniversalThree
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For six labels in rank three, an opposing two-label entry occurs in one jointly effective contact. Any prescribed nonpositive direction may be tested. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {A : Matrix ι (Fin 3) ℝ} {w : ι → ℝ} {I : Finset ι}

variable [DecidableEq ι] {T : Finset ι} {x : Fin 3 → ℝ}

theorem Minimum.detected (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hn : Fintype.card ι = 6) (hc : I.card = 3) (hi : Wins A w I)
    (hz : gap A w I x = 0) {i : ι} (hI : i ∈ I) (hx : (A *ᵥ x) i ≠ 0) :
    Effective A w I i := by
  have he : x ≠ 0 := fun h => hx (by rw [h,mulVec_zero,Pi.zero_apply])
  refine ⟨hc,hI,fun y => sub_nonneg.mpr (hi y),⟨x,he,hz⟩,?_⟩
  intro y hy hg
  obtain ⟨a,rfl⟩ := plane_kernel hi (hm.balanced_two ht hn hc) he hz _ hg
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero (fun h => hy (by rw [h,zero_smul])) hx

theorem Minimum.outgoing (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hn : Fintype.card ι = 6) (hx : x ≠ 0) (hz : gap A w T x ≤ 0) :
    ∃ (S : Finset ι) (y : Fin 3 → ℝ), y ≠ 0 ∧ gap A w S y = 0 ∧
      ∃ i ∈ S \ T, ∃ j ∈ S \ T, i ≠ j ∧ Effective A w S i ∧ Effective A w S j ∧
        Universal.mixed A x y i * Universal.mixed A x y j < 0 := by
  obtain ⟨S,y,hc,hi,hy,hg,i,hI,j,hJ,hij,h⟩ := Universal.outward_pair hm ht hx hz
  exact ⟨S,y,hy,hg,i,hI,j,hJ,hij,
    hm.detected ht hn hc hi hg (mem_sdiff.mp hI).1
      (right_ne_zero_of_mul (left_ne_zero_of_mul h.ne)),
    hm.detected ht hn hc hi hg (mem_sdiff.mp hJ).1
      (right_ne_zero_of_mul (right_ne_zero_of_mul h.ne)),h⟩

theorem Minimum.incoming (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hn : Fintype.card ι = 6) (hc : T.card = 3) (hi : Wins A w T)
    (hx : x ≠ 0) (hz : gap A w T x = 0) :
    ∃ (S : Finset ι) (y : Fin 3 → ℝ), S.card = 3 ∧ Wins A w S ∧ y ≠ 0 ∧ gap A w S y = 0 ∧
      ∃ i ∈ T \ S, ∃ j ∈ T \ S, i ≠ j ∧ Effective A w T i ∧ Effective A w T j ∧
        Universal.mixed A x y i * Universal.mixed A x y j < 0 := by
  obtain ⟨S,y,hc',hi',hy,hg,i,hI,j,hJ,hij,h⟩ := Universal.inward_pair hm ht hi hx hz
  exact ⟨S,y,hc',hi',hy,hg,i,hI,j,hJ,hij,
    hm.detected ht hn hc hi hz (mem_sdiff.mp hI).1
      (left_ne_zero_of_mul (left_ne_zero_of_mul h.ne)),
    hm.detected ht hn hc hi hz (mem_sdiff.mp hJ).1
      (left_ne_zero_of_mul (right_ne_zero_of_mul h.ne)),h⟩

end RA18.Weight
