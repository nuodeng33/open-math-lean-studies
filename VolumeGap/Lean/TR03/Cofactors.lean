module

public import TR03.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The cofactor array of a projection, written without signs by using
its principal minors. The coordinate and the prefix are kept distinct. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Cof
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι} {r : ℕ}

def normSq (v : ι → ℝ) := ∑ i, v i ^ 2

def col (P : Sq ι) (C : Finset ι) (i : ι) :=
  if i ∈ C then (0:ℝ) else minor P (insert i C)

def form (P : Sq ι) (v : ι → ℝ) (C : Finset ι) := ∑ i, v i * col P C i

def total (d : ℕ) (P : Sq ι) (v : ι → ℝ) :=
  ∑ C ∈ powersetCard d univ, form P v C ^ 2

def part (d : ℕ) (i : ι) (f : Finset ι → ℝ) :=
  ∑ C ∈ powersetCard d univ, if i ∈ C then f C else 0

def energy (r : ℕ) (P : Sq ι) (i : ι) := part r i fun C => minor P C ^ 2

def localTotal (d : ℕ) (P : Sq ι) (v : ι → ℝ) (i : ι) :=
  part d i fun C => form P v C ^ 2

omit [DecidableEq ι] in
theorem norm_nonneg (v : ι → ℝ) : 0 ≤ normSq v :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
theorem norm_dot (v : ι → ℝ) : normSq v = v ⬝ᵥ v := by
  simp only [normSq,pow_two,dotProduct]

theorem col_sum (h : Projection P) (C : Finset ι) (ht : P.trace = (C.card:ℝ)+1) :
    form P (fun _ => 1) C = minor P C := by
  rw [← proj_extend h ht]
  simp only [form,col,one_mul]
  have hb : Cᶜ = univ.filter (fun i => i ∉ C) := by ext; simp
  rw [hb,sum_filter]
  simp

theorem part_sum (f : Finset ι → ℝ) (r : ℕ) :
    ∑ i, part r i f = (r:ℝ) * ∑ C ∈ powersetCard r univ, f C := by
  unfold part
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun C hC => ?_
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hC).2]

theorem part_succ (f : Finset ι → ℝ) (r : ℕ) (i : ι) :
    part (r+1) i f = ∑ C ∈ powersetCard r univ, if i ∈ C then 0 else f (insert i C) := by
  unfold part
  rw [← sum_filter]
  have hs : ∑ C ∈ powersetCard r (univ : Finset ι),
        (if i ∈ C then 0 else f (insert i C)) =
      ∑ C ∈ (powersetCard r univ).filter (fun C => i ∉ C), f (insert i C) := by
    rw [sum_filter]
    simp
  rw [hs]
  refine sum_bij' (fun I _ => I.erase i) (fun C _ => insert i C) ?_ ?_ ?_ ?_ ?_
  · intro I hi
    obtain ⟨hI,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_erase_of_mem h,(mem_powersetCard.mp hI).2]; omega⟩,notMem_erase _ _⟩
  · intro C hc
    obtain ⟨hC,h⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_insert_of_notMem h,(mem_powersetCard.mp hC).2]⟩,mem_insert_self _ _⟩
  · exact fun _ hi => insert_erase (mem_filter.mp hi).2
  · exact fun _ hj => erase_insert (mem_filter.mp hj).2
  · intro I hI
    rw [insert_erase (mem_filter.mp hI).2]

theorem energy_sum (P : Sq ι) (r : ℕ) :
    ∑ i, energy r P i = (r:ℝ) * layer r P := part_sum _ _

theorem energy_nn (P : Sq ι) (r : ℕ) (i : ι) : 0 ≤ energy r P i := by
  unfold energy part
  exact sum_nonneg fun _ _ => by split <;> positivity

theorem total_scale (P : Sq ι) (r : ℕ) (v : ι → ℝ) (a : ℝ) :
    total r P (a • v) = a^2 * total r P v := by
  simp only [total,form,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,mul_pow]

theorem total_ones (h : Projection P) (ht : P.trace = (r:ℝ)+1) :
    total r P (fun _ => 1) = layer r P := by
  refine sum_congr rfl fun C hc => ?_
  rw [col_sum h C (by rw [(mem_powersetCard.mp hc).2,ht])]

end TR03.Cof
