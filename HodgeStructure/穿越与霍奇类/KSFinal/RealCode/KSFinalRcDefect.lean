import KSFinalRcCircuit
import Mathlib.Algebra.BigOperators.Fin

namespace KSFinal
namespace RealCode

open RealPairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem first_obstruction (s : Choice ι) (odd : ones s % 2 = 1)
    (hn : 3 ≤ Fintype.card ι) (n : ℕ) (pos : 0 < n) :
    let u := demandA s n
    let v := demandB s n
    (∃ t ∈ evenCode ι, gain u v t + 2*n = Fintype.card ι * (2*n) ∧
      ∀ t' ∈ evenCode ι, gain u v t' ≤ gain u v t) ∧
    (∀ (m : ℕ) (x y : Fin m → Counts ι),
      (∀ l, Letter (evenCode ι) (x l) (y l)) →
      (∀ i, u i ≤ ∑ l, x l i) → (∀ i, v i ≤ ∑ l, y l i) →
      Fintype.card ι * (2*n) ≤ m) ∧
    (∀ (a b : Counts ι) (i : ι), a i = b i →
      ∃ t ∈ evenCode ι, gain a b t = score a b) := by
  dsimp only
  obtain ⟨e,f⟩ := demands s pos
  obtain ⟨i,_,ht,he,le⟩ := odd_distance (demandA s n) (demandB s n) (by rwa [e])
  rw [f,demand_score] at he
  refine ⟨⟨_,ht,he,?_⟩,?_,any_proper⟩
  · intro t h
    have := le t h
    rw [f,demand_score] at this
    omega
  · intro m x y z a b
    simpa [demand_score] using arbitrary_source (pairwise_even hn)
      (demandA s n) (demandB s n) x y z a b

def three : Choice (Fin 3) := ![false,false,true]

theorem example_2_5_10 :
    (∃ s ∈ evenCode (Fin 3), gain (demandA three 1) (demandB three 1) s = 4 ∧
      ∀ t ∈ evenCode (Fin 3), gain (demandA three 1) (demandB three 1) t ≤ 4) ∧
    (∀ (m : ℕ) (x y : Fin m → Counts (Fin 3)),
      (∀ l, Letter (evenCode (Fin 3)) (x l) (y l)) →
      (∀ i, demandA three 1 i ≤ ∑ l, x l i) → (∀ i, demandB three 1 i ≤ ∑ l, y l i) →
      6 ≤ m) := by
  have odd : ones three % 2 = 1 := by norm_num [ones, three, Fin.sum_univ_succ]
  obtain ⟨⟨s,hs,h,l⟩,q,_⟩ := first_obstruction three odd (by decide) 1 (by decide)
  norm_num at h q
  exact ⟨⟨s,hs,h,by rw [← h]; exact l⟩,q⟩

theorem hodge_numbers (t : ℤ) :
    3*3*(1+t+t^2)^2+27*t^2 = 9 + 18*t + 54*t^2 + 18*t^3 + 9*t^4 := by ring

end RealCode
end KSFinal
