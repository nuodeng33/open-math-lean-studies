module

public import RA18.SparseUniversalRows
public import RA18.ExteriorLine
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In rank three on six labels, every tight set has one null line and at least two effective labels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {A : Matrix ι (Fin 3) ℝ} {w : ι → ℝ} {I : Finset ι}

theorem Minimum.triple_line (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hn : Fintype.card ι = 6) (hc : I.card = 3) (hi : Wins A w I) :
    ∃ z : Fin 3 → ℝ, z ≠ 0 ∧ gap A w I z = 0 ∧
      ∀ x, gap A w I x = 0 → ∃ a : ℝ, x = a • z := by
  classical
  have hp := hm.balanced_two ht hn hc
  obtain ⟨z,hz,hg⟩ := hm.lost I hc
  have he := le_antisymm hg (sub_nonneg.mpr (hi z))
  exact ⟨z,hz,he,plane_kernel hi hp hz he⟩

theorem Minimum.triple_pair (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hn : Fintype.card ι = 6) (hc : I.card = 3) (hi : Wins A w I) :
    ∃ i j, i ≠ j ∧ Effective A w I i ∧ Effective A w I j := by
  obtain ⟨z,hz,he,hu⟩ := hm.triple_line ht hn hc hi
  have hh (i) (hI : i ∈ I) (hx : (A *ᵥ z) i ≠ 0) : Effective A w I i := by
    refine ⟨hc,hI,fun x => sub_nonneg.mpr (hi x),⟨z,hz,he⟩,?_⟩
    intro x h hy
    obtain ⟨t,rfl⟩ := hu x hy
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (fun h₀ => h (by rw [h₀,zero_smul])) hx
  obtain ⟨i,hI,j,hJ,hij,ha,hb⟩ := Universal.witness_pair hm (by omega) hi hz he
  exact ⟨i,j,hij,hh i hI ha,hh j hJ hb⟩

theorem Minimum.all_contacts (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hn : Fintype.card ι = 6) : contacts A w = tightSets A w := by
  classical
  ext S
  constructor
  · intro h
    obtain ⟨_,he⟩ := (mem_filter.mp h).2
    exact mem_tight.mpr ⟨he.card,fun x => sub_nonneg.mp (he.psd x)⟩
  intro h
  obtain ⟨hc,hi⟩ := mem_tight.mp h
  obtain ⟨i,_,_,he,_⟩ := hm.triple_pair ht hn hc hi
  exact mem_filter.mpr ⟨mem_univ _,i,he⟩

theorem obstruction_iff_universal :
    ¬ Original ↔ ∃ (r n : ℕ) (B : Frame n r) (v : Fin n → ℝ),
      3 ≤ r ∧ 2*r ≤ n ∧ n ≤ r*(r+1)/2 ∧ Extremal B v ∧ (∀ i, sq (B i) = 1) ∧
        ∀ T : Finset (Fin n), T.card = r → Index.Two (gap B v Tᶜ) := by
  constructor
  · intro h
    obtain ⟨r,n,B,v,hr,hl,hu,he,hs⟩ := failure_iff_unit_rows.mp h
    exact ⟨r,n,B,v,hr,hl,hu,he,hs,fun _ => he.minimum.universal_two he.budget⟩
  rintro ⟨_,_,_,_,_,_,_,he,_⟩
  exact he.failure

end RA18.Weight
