module

public import RA18.LineMenu
public import RA18.SparseContacts
import Mathlib.Algebra.BigOperators.Pi

/-! Effective contacts at a fixed label define intrinsic null lines.
Their span follows from the all-row-count splitting theorem. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r : ℕ} {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}
    {i : ι} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev AtLabel (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (i : ι) :=
  {S : Finset ι // Effective A w S i}

def witnessVector (S : AtLabel A w i) : Fin r → ℝ := Classical.choose S.property.tight

theorem witness_ok (S : AtLabel A w i) :
    witnessVector S ≠ 0 ∧ gap A w S.val (witnessVector S) = 0 :=
  Classical.choose_spec S.property.tight

theorem has_contact (hm : Minimum A w) (hr : 1 ≤ r) (i : ι) : Nonempty (AtLabel A w i) := by
  have hh : (1 : Fin r → ℝ) ≠ 0 :=
    fun h => one_ne_zero (show (1:ℝ) = 0 from congrFun h ⟨0,hr⟩)
  obtain ⟨S,hS,_⟩ := contact_spans hm i hh
  exact ⟨⟨S,hS⟩⟩

def axes (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (i : ι)
    (e : (Fin r → ℝ) ≃ₗ[ℝ] E) : AtLabel A w i → E :=
  fun S => e (witnessVector S)

theorem axes_intrinsic (e : (Fin r → ℝ) ≃ₗ[ℝ] E) (S : AtLabel A w i)
    (x : Fin r → ℝ) : e x ∈ lines (axes A w i e) S ↔ gap A w S.val x = 0 := by
  obtain ⟨hx,hg⟩ := witness_ok S
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    change a • e (witnessVector S) = e x at ha
    rw [← map_smul] at ha
    rw [← e.injective ha]
    have ht := gap_translate S.property.psd hg 0 a
    simpa only [zero_add,gap_zero] using ht
  intro h
  obtain ⟨a,rfl⟩ := S.property.proportional hx hg h
  rw [map_smul]
  exact Submodule.mem_span_singleton.mpr ⟨a,rfl⟩

theorem axes_span (hm : Minimum A w) (i : ι) (e : (Fin r → ℝ) ≃ₗ[ℝ] E) :
    Submodule.span ℝ (Set.range (axes A w i e)) = ⊤ := by
  by_contra hn
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let b := fun j : Fin r => fun a => if j = a then (1:ℝ) else 0
  let h := fun j => f (e (b j))
  have hh (x : Fin r → ℝ) : f (e x) = h ⬝ᵥ x := by
    conv_lhs => rw [pi_eq_sum_univ x]
    rw [map_sum,map_sum,dotProduct]
    exact sum_congr rfl fun j _ => by rw [map_smul,map_smul,smul_eq_mul,mul_comm]
  have hp : h ≠ 0 := by
    intro hz
    apply hf
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    rw [hh,hz,zero_dotProduct];rfl
  obtain ⟨S,hS,hu⟩ := contact_spans hm i hp
  let T : AtLabel A w i := ⟨S,hS⟩
  obtain ⟨hx,hg⟩ := witness_ok T
  have he := hk (Submodule.subset_span (Set.mem_range_self (f := axes A w i e) T))
  exact hu _ hx hg ((hh _).symm.trans (LinearMap.mem_ker.mp he))

end RA18.Weight
