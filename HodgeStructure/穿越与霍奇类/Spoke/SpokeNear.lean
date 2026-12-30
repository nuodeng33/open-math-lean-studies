import SpokePrime
import SpokeLimit

namespace LocalArity
open Finset Polynomial
noncomputable section

theorem approach {p : ℕ} (hp : p.Prime) (ho : Odd p) (s n : ℕ) :
    ∃ i b q : ℕ, 2*s < i ∧ 2*i+1 = p^(4*s+1) ∧ 0 < q ∧ ¬p ∣ q ∧ n < q*p^b ∧
      (2*(q*p^b)+1).Prime ∧ (2*i)*(2*i) < 2*b ∧ 2*b*s ≤ (s+2)*(2*i)*(2*i) ∧
      ∀ (c : ℤ[X]) (m : ℕ),
        let K := relations (opposite (shifted_base p q i i (2*i) c)) (law (q*p^b))
        row _ (m:ℤ[X]) ∈ K ∧
          (row _ (m:ℤ[X]) ∈ localRows K (2*i+1) ↔ p^(2*i+1) ∣ m) := by
  obtain ⟨i,hi,he,hc,hl,hu⟩ := parameters hp ho s
  let b := 2*i*(i+1)+2*i
  have hb : 0 < b := by unfold b; omega
  obtain ⟨q,hq,hn,hm,hpr⟩ := exact_prime hp hb n
  refine ⟨i,b,q,hi,he,hq,hn,hm,hpr,hl,hu,fun c m => ?_⟩
  have hg : (2*i)*max (i+1) (i+1)+i+i ≤ b := by unfold b; rw [max_self]; omega
  have ht := (table_law hp hq ho (show 0 < 2*i by omega) hg hc c).2 m
  rwa [show i+i+1 = 2*i+1 by omega] at ht

end
end LocalArity
