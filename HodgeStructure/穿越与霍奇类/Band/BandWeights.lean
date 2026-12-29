import BandBase

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def mass (b : ι → ℝ) (i j : ι) : ℝ := by
  classical
  exact if i = j then 0 else b i * b j

def part (b : ι → ℝ) (i : ι) := ∑ j, mass b i j

def weights (b : ι → ℝ) (i : ι) := part b i / (∑ j, part b j)

omit [Fintype ι] in
theorem symmetric (b : ι → ℝ) (i j : ι) : mass b i j = mass b j i := by
  classical
  by_cases h : i = j
  · rw [h]
  · simp [mass, h, Ne.symm h, mul_comm]

omit [Fintype ι] in
theorem mass_nn {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (i j : ι) : 0 ≤ mass b i j := by
  unfold mass
  split
  · exact le_rfl
  · exact mul_nonneg (hb i) (hb j)

theorem part_nn {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (i : ι) : 0 ≤ part b i :=
  sum_nonneg fun j _ => mass_nn hb i j

theorem part_pos {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hs : ∃ i j, i ≠ j ∧ 0 < b i ∧ 0 < b j) : 0 < ∑ j, part b j := by
  obtain ⟨i,j,hij,hi,hj⟩ := hs
  apply sum_pos' (fun k _ => part_nn hb k)
  refine ⟨i,mem_univ _,sum_pos' (fun k _ => mass_nn hb i k) ?_⟩
  exact ⟨j,mem_univ _,by simpa [mass,hij] using mul_pos hi hj⟩

theorem part_small {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (i : ι) :
    2 * part b i ≤ ∑ j, part b j := by
  classical
  have h : ∀ j, mass b i j ≤ part b j := by
    intro j
    rw [symmetric]
    exact single_le_sum (f:=mass b j) (fun k _ => mass_nn hb j k) (mem_univ i)
  have e : part b i = ∑ j ∈ univ.erase i, mass b i j := by
    unfold part
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp [mass]
  rw [two_mul, ← sum_erase_add _ _ (mem_univ i)]
  exact add_le_add_left (e.le.trans (sum_le_sum (fun j _ => h j))) _

theorem balance {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hs : ∃ i j, i ≠ j ∧ 0 < b i ∧ 0 < b j) : Balanced (weights b) := by
  have ep := part_pos hb hs
  refine ⟨fun i => div_nonneg (part_nn hb i) ep.le, ?_, ?_⟩
  · unfold weights
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, mul_inv_cancel₀ ep.ne']
  · intro i
    unfold weights
    rw [← mul_div_assoc, div_le_iff₀ ep, one_mul]
    exact part_small hb i

theorem active {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (i : ι)
    (hp : 0 < weights b i) : 0 < b i := by
  by_contra! hn
  have h := hn.antisymm (hb i)
  have ez : part b i = 0 := by simp [part, mass, h]
  simp [weights, ez] at hp

theorem signed_strict {b : ι → ℝ} {v : ι → κ → ℝ} {c : ℝ}
    (hb : ∀ i, 0 ≤ b i) (hs : ∃ i j, i ≠ j ∧ 0 < b i ∧ 0 < b j)
    (hp : ∀ i j, 0 < b i → 0 < b j → i ≠ j → c < dot (v i) (v j)) :
    c < dot (avg (weights b) v) (avg (weights b) v) :=
  strictMean (balance hb hs) fun i j hi hj => hp i j (active hb i hi) (active hb j hj)

end Band
