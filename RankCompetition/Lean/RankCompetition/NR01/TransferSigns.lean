module

public import RankCompetition.NR01.TransferCodes
public import RankCompetition.NR01.OddPolygon

/-! Every nonnegative factorization of the regular polygon matrix gives
a reversible system. The masks can be chosen between the union of two
adjacent row supports and the zero set of the incident column. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

open Odd.Gon

variable {n r : ℕ}

def before (j : Fin n) : Fin n :=
  if h : j.val = 0 then ⟨n-1,by omega⟩ else ⟨j.val-1,by omega⟩

lemma incident_angles (i j : Fin n) :
    slack n (before i) j = cos (theta n) - cos (ray j - ray i + theta n) ∧
    slack n i j = cos (theta n) - cos (ray j - ray i - theta n) := by
  unfold slack entry ray
  push_cast
  have ht := full_turn (n := n) (Nat.zero_lt_of_lt i.isLt)
  constructor
  · by_cases hi : i.val = 0
    · have he : ((before i).val:ℝ) = (n:ℝ)-1 := by
        simp [before,hi,Nat.cast_sub (by omega : 1 ≤ n)]
      rw [he,hi]
      push_cast
      rw [show (2*((n:ℝ)-1)+1-2*j.val) * theta n =
        2*π - (2*j.val*theta n - 2*0*theta n + theta n) by linear_combination 2*ht,
        cos_two_pi_sub]
    have he : ((before i).val:ℝ) = (i.val:ℝ)-1 := by
      simp [before,hi,Nat.cast_sub (by omega : 1 ≤ i.val)]
    rw [he, show (2*((i.val:ℝ)-1)+1-2*j.val) * theta n =
        -(2*j.val*theta n - 2*i.val*theta n + theta n) by ring, cos_neg]
  rw [show (2*(i.val:ℝ)+1-2*j.val) * theta n =
        -(2*j.val*theta n - 2*i.val*theta n - theta n) by ring, cos_neg]

lemma separating_height (hn : 3 ≤ n) :
    ∃ f : Fin n → ℝ, Function.Injective f ∧
      ∀ i : Fin n, ∃ a b : ℝ, ∀ j : Fin n,
        f j - f i = a * slack n (before i) j + b * slack n i j := by
  let f := fun (l : ℝ) (i : Fin n) => cos (ray i) + l*sin (ray i)
  let bad (p : Fin n × Fin n) :=
    (cos (ray p.2) - cos (ray p.1)) / (sin (ray p.1) - sin (ray p.2))
  obtain ⟨l,hl⟩ := (Set.finite_range bad).exists_notMem
  refine ⟨f l,?_,?_⟩
  · intro i j he
    by_cases h : sin (ray i) = sin (ray j)
    · apply root_inj n
      apply Complex.ext
      · unfold f at he
        rw [h] at he
        simpa using add_right_cancel he
      simpa using h
    apply (hl ⟨(i,j),?_⟩).elim
    unfold bad
    exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by unfold f at he; dsimp; linarith)
  intro i
  let g := l*cos (ray i) - sin (ray i)
  let c := cos (theta n)
  let s := sin (theta n)
  have hc : 0 < c := Odd.Gon.cos_pos hn
  have hs : 0 < s := Odd.Gon.sin_pos hn
  refine ⟨(-f l i/c+g/s)/2,(-f l i/c-g/s)/2,fun j => ?_⟩
  rw [(incident_angles i j).1, (incident_angles i j).2,
    cos_add,cos_sub (ray j - ray i) (theta n)]
  have h₀ : f l j = f l i * cos (ray j - ray i) + g * sin (ray j - ray i) := by
    unfold f g
    rw [cos_sub,sin_sub]
    linear_combination -(cos (ray j) + l*sin (ray j)) * Real.sin_sq_add_cos_sq (ray i)
  rw [h₀]
  unfold c s at *
  field_simp
  ring

def Masks (u : Fin n → Fin r → ℝ) (v : Fin r → Fin n → ℝ)
    (A : Fin n → Finset (Fin r)) :=
  ∀ i k, (k ∉ A i → u (before i) k = 0 ∧ u i k = 0) ∧ (k ∈ A i → v k i = 0)

variable {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
  {A : Fin n → Finset (Fin r)}

def rowMasks (u : Fin n → Fin r → ℝ) (i : Fin n) :=
  univ.filter fun k => u (before i) k ≠ 0 ∨ u i k ≠ 0

lemma masks_of_factors (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) :
    Masks u v (rowMasks u) := by
  intro i k
  constructor
  · simp [rowMasks]
  intro h
  have hz (l) (hl : slack n l i = 0) (hk : u l k ≠ 0) : v k i = 0 := by
    rw [he] at hl
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hu l j) (hv j i))).mp hl k (mem_univ _))).resolve_left hk
  rcases (mem_filter.mp h).2 with h₁ | h₂
  · exact hz _ (by simp [(incident_angles i i).1]) h₁
  exact hz _ (by simp [(incident_angles i i).2]) h₂

theorem Masks.reversible (hm : Masks u v A) (hn : 3 ≤ n)
    (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) :
    Reversible A := by
  obtain ⟨f,hf,h⟩ := separating_height hn
  choose a b hab using h
  let g := fun i k => a i * u (before i) k + b i * u i k
  let P := fun i => (A i).filter fun k => 0 < g i k
  have h₀ (i j) : f j - f i = ∑ k, g i k * v k j := by
    rw [hab i j, he, he]
    simp only [g,add_mul,Finset.mul_sum,sum_add_distrib,mul_assoc]
  have hz (i k) (hk : k ∉ A i) : g i k = 0 := by
    obtain ⟨h₁,h₂⟩ := (hm i k).1 hk
    simp [g,h₁,h₂]
  have hl (i j) (hp : P i ⊆ A j) : f j ≤ f i := by
    rw [← sub_nonpos,h₀]
    apply sum_nonpos
    intro k _
    by_cases hk : k ∈ A i
    · rcases le_or_gt (g i k) 0 with h₁ | h₁
      · exact mul_nonpos_of_nonpos_of_nonneg h₁ (hv k j)
      rw [(hm j k).2 (hp (mem_filter.mpr ⟨hk,h₁⟩)),mul_zero]
    rw [hz i k hk,zero_mul]
  have hr (i j) (hp : A i \ P i ⊆ A j) : f i ≤ f j := by
    rw [← sub_nonneg,h₀]
    apply sum_nonneg
    intro k _
    by_cases hk : k ∈ A i
    · rcases le_or_gt (g i k) 0 with h₁ | h₁
      · have hn' : k ∉ P i := fun h₂ => h₁.not_gt (mem_filter.mp h₂).2
        rw [(hm j k).2 (hp (mem_sdiff.mpr ⟨hk,hn'⟩)),mul_zero]
      exact mul_nonneg h₁.le (hv k j)
    rw [hz i k hk,zero_mul]
  exact ⟨P,fun _ => filter_subset _ _,
    fun i j h₁ h₂ => hf (le_antisymm (hl j i h₂) (hl i j h₁)),
    fun i j h₁ h₂ => hf (le_antisymm (hr i j h₁) (hr j i h₂))⟩

end RankCompetition.NR01.Transfer
