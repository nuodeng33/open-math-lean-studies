import JpCost

noncomputable section

open Finset Classical
namespace Jump

def budget (n : ℕ) := if n ≤ 6 then n - 2 else cost n

theorem budget_le (n : ℕ) : budget n ≤ cost n := by
  unfold budget cost
  split
  · have h : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
    rcases h with h|h|h|h|h|h|h <;> subst n <;> decide
  · exact le_rfl

theorem budget_join (a b : ℕ) : budget a + budget b ≤ budget (a+b) := by
  by_cases h : a+b ≤ 6
  · unfold budget; split_ifs <;> omega
  · rw [show budget (a+b)=cost (a+b) by simp [budget,h]]
    exact (Nat.add_le_add (budget_le _) (budget_le _)).trans (add_cost a b)

theorem budget_shift {b : ℕ} (hb : 2 ≤ b) (t : ℕ) : budget b + t ≤ budget (b+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, ← add_assoc]
    refine le_trans (Nat.add_le_add_right ih _) ?_
    generalize h : b+t = z
    have hd := budget_le z
    have hz := diff_cost z
    by_cases he : z+1 ≤ 6
    · have hze : z ≤ 6 := by omega
      simp only [budget,hze,he,↓reduceIte]
      omega
    · rw [show budget (z+1)=cost (z+1) by simp [budget,he]]
      omega

def fee (p n : ℕ) := if p = 2 then 0 else budget n

variable {I : Type}

theorem orbit_budget (s : Finset I) (f : I → ℕ)
    {m p r : ℕ} (pp : 2 ≤ p) (size : s.card = p-1)
    (hm : 1 ≤ m) (hr : 1 ≤ r)
    (bound : ∀ i ∈ s, m ≤ f i) :
    (∑ i ∈ s, fee p (f i+m)) + budget (r+m) + m*(p-1)
      ≤ budget (r + m + ∑ i ∈ s, f i) := by
  have base : (p-1)*m ≤ ∑ i ∈ s, f i := by
    simpa [size] using sum_le_sum bound
  by_cases eq : p = 2
  · subst p
    simp only [fee,↓reduceIte, sum_const_zero,zero_add]
    have hv := budget_shift (b:=r+m) (by omega) (∑ i ∈ s, f i)
    simp only [Nat.reduceSub,mul_one,one_mul] at *
    omega
  by_cases six : r + m + ∑ i ∈ s, f i ≤ 6
  · have b2 := Nat.mul_le_mul_right m (show 2 ≤ p-1 by omega)
    have mo : m=1 := by omega
    subst m
    have s' : (∑ i ∈ s, fee p (f i+1)) + (p-1) = ∑ i ∈ s, f i := by
      have aux : ∀ i ∈ s, fee p (f i+1) + 1 = f i := by
        intro i hi
        have li := bound i hi
        have ui := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hi
        have si : f i+1 ≤ 6 := by omega
        simp only [fee, budget,eq,si,↓reduceIte]
        omega
      have e := sum_congr (s₂:=s) rfl aux
      simpa [sum_add_distrib,size] using e
    have sm : r+1 ≤ 6 := by omega
    rw [show budget (r+1)=r+1-2 by simp [budget,sm],
        show budget (r+1+∑ i ∈ s, f i) = r+1+(∑ i ∈ s, f i)-2 by simp [budget,six]]
    omega
  rw [show budget (r+m+∑ i ∈ s, f i) = cost (r+m+∑ i ∈ s, f i) by simp [budget,six]]
  refine le_trans ?_ (orbit_cost s f pp size hm hr (fun e => (eq e).elim) bound)
  have sums : (∑ i ∈ s, fee p (f i+m)) ≤ ∑ i ∈ s, cost (f i+m) := by
    apply sum_le_sum
    intro i _
    simpa [fee,eq] using budget_le (f i+m)
  exact Nat.add_le_add_right (Nat.add_le_add sums (budget_le _)) _

end Jump
