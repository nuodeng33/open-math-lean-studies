import DyadAll

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop}

theorem minusChain {a b : ℕ → H} (ha : Chain a) (hb : Chain b) :
    Chain (fun n => a n - b n) := by
  constructor
  · simp only [smul_sub,ha.first,hb.first,sub_self]
  · intro k
    simp only [smul_sub,ha.step,hb.step]

theorem totalChain (hy : ∀ i, Chain (y i)) :
    Chain (fun n => ∑ i, y i n) := by
  constructor
  · rw [Finset.smul_sum]
    exact Finset.sum_eq_zero (fun i _ => (hy i).first)
  · intro k
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (hy i).step k

theorem omitOne [IsDivisibleBy H ℕ] (h : Test P x) (hy : ∀ i, Chain (y i)) (j : ι) :
    ∃ f : G →+ H, ∀ i, i ≠ j → ∀ n, f (x i n) = y i n := by
  classical
  let : Nonempty ι := ⟨j⟩
  let z : ι → ℕ → H :=
    fun i n => y i n - (if i=j then ∑ a, y a n else 0)
  have hz : Live P z := by
    constructor
    · intro i
      by_cases e : i = j
      · simpa [z,e] using minusChain (hy i) (totalChain hy)
      · simpa only [z,ite_eq_right e,sub_zero] using hy i
    · intro _ n
      simp [z,Finset.sum_sub_distrib]
  obtain ⟨f,hf⟩ := realizeAll h hz
  refine ⟨f,fun i hi n => ?_⟩
  simpa [z,hi] using hf i n

theorem askProper [IsDivisibleBy H ℕ] (h : Test P x) (hy : ∀ i, Chain (y i))
    (s : Set ι) (hs : ∃ j, j ∉ s) :
    ∃ f : G →+ H, ∀ i ∈ s, ∀ n, f (x i n) = y i n := by
  obtain ⟨j,hj⟩ := hs
  obtain ⟨f,hf⟩ := omitOne h hy j
  exact ⟨f,fun i hi => hf i (fun e => hj (e ▸ hi))⟩

end Dyad
