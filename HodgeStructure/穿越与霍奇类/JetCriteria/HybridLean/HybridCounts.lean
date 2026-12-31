import HybridBoundary

namespace CompactBoundary

def powerDegree (p : ℕ) : ℕ := if p = 2 then 6 else if p ≤ 4 then 4 else 3

def blockCount (p : ℕ) : ℕ := if p ≤ 4 then 1 else (p-3)/2

theorem group_bound {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ blockCount p ∧ blockCount p ≤ p ∧
    (2*p+1)+1+(blockCount p-1)*(powerDegree p-1) ≤ (p-1)*powerDegree p := by
  unfold blockCount powerDegree
  split_ifs <;> omega

theorem exponent_budgets {p : ℕ} (hp : 2 ≤ p) :
    let h := powerDegree p
    let b := blockCount p
    (h+(b-1)*(h-1) ≤ p*h-(2*p+1)) ∧
    (2*h+1+(b-1)*(h-1) ≤ (p+1)*h-(2*p+1)) := by
  have he := (group_bound hp).2.2
  have h0 : (p-1)*powerDegree p + powerDegree p = p * powerDegree p := by
    rw [← Nat.succ_mul]
    congr
    omega
  dsimp only
  rw [Nat.succ_mul p (powerDegree p)]
  omega

theorem evaluation_defect {p r : ℕ} (hp : 2 ≤ p) (hr : r ≤ 2*p) :
    let N := 2*p+1
    p+1 ≤ N-2 ∧ p+1 ≤ 2*N - blockCount p -r := by
  have hc := (group_bound hp).2.1
  dsimp only
  omega

theorem few {p r : ℕ} (hp : 2 ≤ p) (hr : r ≤ 2*p) :
    let h := powerDegree p
    let b := blockCount p
    let N := 2*p+1
    (h+(b-1)*(h-1) ≤ p*h-N) ∧
    (2*h+1+(b-1)*(h-1) ≤ (p+1)*h-N) ∧
    p+1 ≤ N-2 ∧ p+1 ≤ 2*N-b-r :=
  ⟨(exponent_budgets hp).1,(exponent_budgets hp).2,evaluation_defect hp hr⟩

theorem stamp_indices (n u v M c s a : ℕ)
    (Hc : 1 ≤ c) (Hv : c ≤ v) (Huv : v ≤ u) (Hu : u ≤ n) (Hk : v < n)
    (Hm : M > n) (Hs : s+c=M) (Ha : a+1=M+n) :
    let q := v+1-c
    q ≤ s ∧ c+q=v+1 ∧ n+s-(a-u+1)=u-c ∧
    (a-v)-s=n-v+c-1 ∧ n-v ≤ a-v-s ∧ s+(n-v-1)<a-v := by
  dsimp only
  omega

end CompactBoundary
