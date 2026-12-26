module

public import TR03.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Log concavity and monotonicity of ratios of elementary symmetric functions.
The coefficients are updated one variable at a time. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Finset
variable {ι : Type*} {s : Finset ι} {l : ι → ℝ} {a : ι}

@[simp] theorem elem_zero (s : Finset ι) (l : ι → ℝ) : elem s 0 l = 1 := by
  simp [elem]

@[simp] theorem empty_elem_succ (k : ℕ) (l : ι → ℝ) : elem ∅ (k+1) l = 0 := by
  have he : powersetCard (k+1) (∅ : Finset ι) = ∅ := by
    rw [← not_nonempty_iff_eq_empty,powersetCard_nonempty,card_empty]; omega
  simp only [elem,he,sum_empty]

theorem elem_congr {f g : ι → ℝ} (h : ∀ i ∈ s, f i = g i) (k : ℕ) :
    elem s k f = elem s k g := by
  refine sum_congr rfl fun I hI => prod_congr rfl ?_
  exact fun i hi => h i ((mem_powersetCard.mp hI).1 hi)

theorem elem_embedding {β : Type*} (e : ι ↪ β) (s : Finset ι) (f : β → ℝ) (k : ℕ) :
    elem (s.map e) k f = elem s k (f ∘ e) := by
  unfold elem
  rw [powersetCard_map,sum_map]
  refine sum_congr rfl fun I _ => ?_
  exact prod_map I e f

theorem elem_smul (s : Finset ι) (l : ι → ℝ) (c : ℝ) (k : ℕ) :
    elem s k (fun i => c * l i) = c^k * elem s k l := by
  rw [elem,elem,mul_sum]
  refine sum_congr rfl fun I hI => ?_
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hI).2]

variable [DecidableEq ι]

theorem elem_insert (ha : a ∉ s) (k : ℕ) (l : ι → ℝ) :
    elem (insert a s) (k+1) l = elem s (k+1) l + l a * elem s k l := by
  have nn (I : Finset ι) (hI : I ∈ powersetCard k s) : a ∉ I :=
    fun h => ha ((mem_powersetCard.mp hI).1 h)
  have dis : Disjoint (powersetCard (k+1) s) ((powersetCard k s).image (insert a)) := by
    rw [disjoint_left]
    intro I hi he
    obtain ⟨J,_,rfl⟩ := mem_image.mp he
    exact ha ((mem_powersetCard.mp hi).1 (mem_insert_self _ _))
  have inj : Set.InjOn (insert a) (↑(powersetCard k s) : Set (Finset ι)) := by
    intro I hI J hJ hij
    simpa only [erase_insert (nn I hI),erase_insert (nn J hJ)] using
      congrArg (fun K : Finset ι => K.erase a) hij
  unfold elem
  rw [powersetCard_succ_insert ha,sum_union dis,sum_image inj,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun I hi => prod_insert (nn I hi))

omit [DecidableEq ι] in
theorem elem_log (l : ι → ℝ) (s : Finset ι) (hl : ∀ i ∈ s, 0 ≤ l i)
    (j k : ℕ) (hj : j ≤ k) :
    elem s (k+1) l * elem s j l ≤ elem s k l * elem s (j+1) l := by
  classical
  induction s using Finset.induction_on generalizing j k with
  | empty => simp
  | @insert a s ha ih =>
    have hp := hl a (mem_insert_self _ _)
    have hs : ∀ i ∈ s, 0 ≤ l i := fun i hi => hl i (mem_insert_of_mem hi)
    rcases k with _|k
    · have : j = 0 := by omega
      rw [this,mul_comm]
    rcases j with _|j
    · rw [elem_zero,elem_insert ha,elem_insert ha,elem_insert ha,elem_zero]
      have hh := ih hs 0 (k+1) (by omega)
      rw [elem_zero] at hh
      linarith only [hh,mul_nonneg hp (mul_nonneg (elem_nonneg hs k) (elem_nonneg hs 1)),
        mul_nonneg (sq_nonneg (l a)) (elem_nonneg hs k)]
    by_cases h : j = k
    · subst j; rw [mul_comm]
    rw [elem_insert ha,elem_insert ha,elem_insert ha,elem_insert ha]
    linarith only [ih hs (j+1) (k+1) hj,
      mul_le_mul_of_nonneg_left (ih hs j (k+1) (by omega)) hp,
      mul_le_mul_of_nonneg_left (ih hs (j+1) k (by omega : j+1 ≤ k)) hp,
      mul_le_mul_of_nonneg_left (ih hs j k (by omega)) (sq_nonneg (l a))]

def rho (s : Finset ι) (k : ℕ) (l : ι → ℝ) := elem s (k+1) l / elem s k l

omit [DecidableEq ι] in
theorem rho_smul (s : Finset ι) (k : ℕ) (l : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    rho s k (fun i => c * l i) = c * rho s k l := by
  rw [rho,rho,elem_smul,elem_smul,pow_succ,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ hc.ne'),
    mul_div_assoc]

omit [DecidableEq ι] in
theorem rho_congr {f g : ι → ℝ} (h : ∀ i ∈ s, f i = g i) (k : ℕ) :
    rho s k f = rho s k g := by rw [rho,rho,elem_congr h,elem_congr h]

omit [DecidableEq ι] in
theorem rho_pos (hl : Positive l) {k : ℕ} (hk : k < s.card) : 0 < rho s k l :=
  div_pos (elem_pos hl hk) (elem_pos hl hk.le)

theorem rho_mono_one {f g : ι → ℝ} (hf : Positive f) (hg : Positive g)
    (h : ∀ i ∈ s, f i = g i) (he : f a ≤ g a) (ha : a ∉ s) (k : ℕ) (hk : k ≤ (insert a s).card) :
    rho (insert a s) k f ≤ rho (insert a s) k g := by
  rw [rho,rho,div_le_div_iff₀ (elem_pos hf hk) (elem_pos hg hk)]
  have h' := elem_congr h
  have hg' : ∀ i ∈ s, 0 ≤ g i := fun i _ => (hg i).le
  cases k with
  | zero => simp only [elem_zero,elem_insert ha,h',mul_one]; exact add_le_add_right he _
  | succ k =>
    simp only [elem_insert ha,h']
    have hu := mul_nonneg (sub_nonneg.mpr he)
      (sub_nonneg.mpr (elem_log g s hg' k (k+1) (by omega)))
    linarith only [hu]

omit [DecidableEq ι] in
theorem rho_mono {f g : ι → ℝ} (hf : Positive f) (hg : Positive g)
    (h : ∀ i ∈ s, f i ≤ g i) (k : ℕ) (hk : k ≤ s.card) :
    rho s k f ≤ rho s k g := by
  classical
  have hp (t : Finset ι) : Positive (t.piecewise g f) := by
    intro i
    simp only [Finset.piecewise]
    split
    · exact hg i
    · exact hf i
  have he (t : Finset ι) (ht : t ⊆ s) : rho s k f ≤ rho s k (t.piecewise g f) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hi : a ∈ s := ht (mem_insert_self _ _)
      refine (ih (fun i h' => ht (mem_insert_of_mem h'))).trans ?_
      have hh := rho_mono_one (s := s.erase a) (a := a) (hp t) (hp (insert a t))
        (by intro i hI; simp [Finset.piecewise,(mem_erase.mp hI).1])
        (by simpa [Finset.piecewise,ha] using h a hi)
        (notMem_erase _ _) k (by rwa [insert_erase hi])
      rwa [insert_erase hi] at hh
  exact (he s (Subset.refl s)).trans_eq
    (rho_congr (fun i hi => by simp [Finset.piecewise,hi]) k)

theorem rho_insert (hl : Positive l) (ha : a ∉ s) (k : ℕ) (hk : k ≤ s.card) :
    rho s k l ≤ rho (insert a s) k l := by
  rw [rho,rho,div_le_div_iff₀ (elem_pos hl hk)
    (elem_pos hl (by rw [card_insert_of_notMem ha];omega))]
  cases k with
  | zero => simp only [elem_zero,elem_insert ha,mul_one]; exact le_add_of_nonneg_right (hl a).le
  | succ k =>
    simp only [elem_insert ha]
    have hu := mul_le_mul_of_nonneg_left
      (elem_log l s (fun i _ => (hl i).le) k (k+1) (by omega)) (hl a).le
    linarith only [hu]

end TR03
