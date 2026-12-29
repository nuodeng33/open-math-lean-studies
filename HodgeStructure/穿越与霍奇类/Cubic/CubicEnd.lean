import CubicMean

namespace CubicBlocks

variable {l m : ℤ}

theorem jointBound (hl : 0 ≤ l) (hm : 0 ≤ m) (eq : l*(l+1)=3*m^2)
    (M : Place → Block) (d : Place → ℤ) (h : Fits M d)
    (budget : ∑ i, d i ≤ 6*(2+3*(l+m))) : ∏ i, gain (M i) ≤ (2*l+1)^6 := by
  choose a t hd hg ha ht hq _ using fun i => optimal (h i)
  let b : Place → ℤ := fun i => t i - a i
  have p : ∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ a i*(a i+1) ≤ 3*(b i)^2 :=
    fun i => ⟨ha i, sub_nonneg.mpr (ht i),hq i⟩
  have sumt : (∑ i, a i) + (∑ i, b i) ≤ 6*(l+m) := by
    simp_rw [hd] at budget
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at budget
    have s : (∑ _ : Place, (2 : ℤ)) = 12 := by simp [Place]
    rw [s] at budget
    unfold b
    rw [Finset.sum_sub_distrib]
    omega
  have key := aggregate hl hm eq p sumt
  apply sixProd (g := fun i => gain (M i)) (fun i => abs_nonneg _)
  simp_rw [hg]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have s : (∑ _ : Place, (1 : ℤ)) = 6 := by simp [Place]
  rw [s]
  omega

theorem price (hl : 0 ≤ l) (hm : 0 ≤ m) (eq : l*(l+1)=3*m^2) :
    ∃ (M : Place → Block) (d : Place → ℤ), Fits M d ∧
      (∑ i, d i) = 6*(2+3*(l+m)) ∧ (∏ i, gain (M i)) = (2*l+1)^6 := by
  let B := form (l+m) m m (-2*m) l
  have hg : gain B = 2*l+1 := by
    unfold B
    rw [measured,show side l = l from max_eq_left (by omega)]
  refine ⟨fun _ => B,fun _ => 2+3*(l+m),fun _ => build (pell m l hm hl eq),?_,?_⟩
  · simp [Place]
  · simp [hg,Place]

/-- Maximum over all six nonnegative integer blocks. No isometry or
    equal allocation of the cost is assumed. -/
theorem jointSharp (n : ℕ) :
    ∃ (l m : ℤ) (M : Place → Block) (d : Place → ℤ),
        (n : ℤ) ≤ l ∧ l*(l+1)=3*m^2 ∧ Fits M d ∧ (∑ i, d i) = 6*(2+3*(l+m)) ∧
        (∏ i, gain (M i)) = (2*l+1)^6 ∧ ∀ N e, Fits N e →
          (∑ i, e i) ≤ (∑ i, d i) → ∏ i, gain (N i) ≤ ∏ i, gain (M i) := by
  obtain ⟨l,m,h,h0,hq⟩ := unbounded n
  have hl : 0 ≤ l := by omega
  obtain ⟨M,d,h1,h2,h3⟩ := price hl h0 hq
  refine ⟨l,m,M,d,h,hq,h1,h2,h3,?_⟩
  intro N e hv he
  rw [h2] at he
  rw [h3]
  exact jointBound hl h0 hq N e hv he

theorem jointFirst (M : Place → Block) (d : Place → ℤ)
    (h : Fits M d) (c : ∑ i, d i ≤ 102) : ∏ i, gain (M i) ≤ 117649 :=
  jointBound (l := 3) (m := 2) (by decide) (by decide) (by decide) M d h c

end CubicBlocks
