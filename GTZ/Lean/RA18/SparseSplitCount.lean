module

public import RA18.SparseSplit

/-! Counting the effective contacts at each label and then all simple
contacts. No genericity of the input matrix or the witnesses is assumed. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ} {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}

def contactsAt (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (i : ι) : Finset (Finset ι) :=
  univ.filter fun S => Effective A w S i

def contacts (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) : Finset (Finset ι) :=
  univ.filter fun S => ∃ i, Effective A w S i

theorem contact_count (hm : Minimum A w) (i : ι) :
    r ≤ (contactsAt A w i).card := by
  by_contra! h
  let y : Finset ι → (Fin r → ℝ) := fun S =>
    if he : Effective A w S i then Classical.choose he.tight else 0
  let B : Matrix (Finset ι) (Fin r) ℝ := Matrix.of y
  obtain ⟨u,hu,hz⟩ := small_cut B h
  obtain ⟨T,hT,ht⟩ := contact_spans hm i hu
  have he : y T ≠ 0 ∧ gap A w T (y T) = 0 := by
    dsimp only [y]
    rw [dite_eq_left hT]
    exact Classical.choose_spec hT.tight
  apply ht _ he.1 he.2
  rw [dotProduct_comm]
  exact hz T (mem_filter.mpr ⟨mem_univ _,hT⟩)

theorem total_contacts (hm : Minimum A w) (hr : 1 ≤ r) :
    Fintype.card ι ≤ (contacts A w).card := by
  let C := contacts A w
  have hrow (i : ι) : r ≤ ∑ T ∈ C, if i ∈ T then 1 else 0 := by
    have hs : contactsAt A w i ⊆ C.filter fun T => i ∈ T := by
      intro T hT
      have he := (mem_filter.mp hT).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,he⟩,he.mem⟩
    rw [← sum_filter]
    simpa using (contact_count hm i).trans (card_le_card hs)
  have hcol (T) (hT : T ∈ C) : (∑ i, if i ∈ T then 1 else 0) = r := by
    obtain ⟨i,he⟩ := (mem_filter.mp hT).2
    simpa using he.card
  have he := sum_le_sum (s := univ) fun i _ => hrow i
  rw [sum_comm (s := univ) (t := C),sum_congr rfl hcol,sum_const,sum_const,card_univ,
    smul_eq_mul,smul_eq_mul] at he
  exact Nat.le_of_mul_le_mul_right he hr

end RA18.Weight
