import JpAtoms

noncomputable section

open Finset Classical
namespace Jump

def cost (n : ℕ) := ((n-1)^2)/4

theorem diff_cost (n : ℕ) : cost (n+1) = cost n + n/2 := by
  rcases n with _|n
  · decide
  simp only [cost, Nat.add_sub_cancel]
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,show (k+k)^2=4*k^2 by ring,
        show (k+k+1)^2=4*(k^2+k)+1 by ring]
    omega
  · rw [hk,show (2*k+1)^2=4*(k^2+k)+1 by ring,
        show (2*k+1+1)^2=4*(k^2+2*k+1) by ring]
    omega

theorem shift_cost {a b : ℕ} (ab : a ≤ b) (t : ℕ) :
    cost (a+t) + cost b ≤ cost (b+t) + cost a := by
  induction t with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [← add_assoc,← add_assoc b,diff_cost,diff_cost]
    omega

theorem add_cost (a b : ℕ) : cost a + cost b ≤ cost (a+b) := by
  simpa [add_comm,cost] using shift_cost (Nat.zero_le a) b

theorem twice_cost (m : ℕ) : cost (2*m) = m*(m-1) := by
  cases m with
  | zero => decide
  | succ m =>
    unfold cost
    rw [show 2*(m+1)-1=2*m+1 by omega,show (2*m+1)^2=4*((m+1)*m)+1 by ring,
        Nat.add_sub_cancel]
    omega

theorem base_bound {p m : ℕ} (pp : 2 ≤ p) (hm : 1 ≤ m) (small : p=2 → m=1) :
    (p-1)*cost (m+m) + cost (1+m) + m*(p-1) ≤ cost (1+m+(p-1)*m) := by
  by_cases eq : p = 2
  · rw [eq,small eq]; decide
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show 3 ≤ p by omega)
  rw [ha,show 3+a-1=a+2 by omega, ← two_mul,twice_cost,
    show (a+2)*(m*(m-1)) + cost (1+m) + m*(a+2) = (a+2)*m^2 + cost (1+m) by
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show 1+b-1=b by omega]
      ring]
  unfold cost
  rw [show 1+m-1=m by omega,show 1+m+(a+2)*m-1=m+(a+2)*m by omega,
      show (m+(a+2)*m)^2=4*((a+2)*m^2)+m^2+a*(a+2)*m^2 by ring]
  omega

variable {I : Type}

theorem add_rows (s : Finset I) (f : I → ℕ)
    {m b : ℕ} (mb : m ≤ b) (bound : ∀ i ∈ s, m ≤ f i) :
    (∑ i ∈ s, cost (f i+m)) + cost (b+s.card*m)
      ≤ cost (b + ∑ i ∈ s, f i) + s.card*cost (m+m) := by
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert a s ha ih =>
    have rest := ih (b:=b+m) (by omega)
      (fun i h => bound i (mem_insert_of_mem h))
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (bound a (mem_insert_self a s))
    have step := shift_cost (a:=m+m) (b:=b+m+∑ i ∈ s, f i) (by omega) u
    rw [sum_insert ha,sum_insert ha,card_insert_of_notMem ha,Nat.succ_mul,Nat.succ_mul,hu]
    rw [show (m+u)+m=m+m+u by omega,show b+(s.card*m+m)=b+m+s.card*m by omega,
        show b+(m+u+∑ i ∈ s, f i)=b+m+(∑ i ∈ s, f i)+u by omega]
    omega

theorem orbit_cost (s : Finset I) (f : I → ℕ)
    {m p r : ℕ} (pp : 2 ≤ p) (size : s.card = p-1)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (small : p=2 → m=1)
    (bound : ∀ i ∈ s, m ≤ f i) :
    (∑ i ∈ s, cost (f i+m)) + cost (r+m) + m*(p-1)
      ≤ cost (r + m + ∑ i ∈ s, f i) := by
  have base := base_bound pp hm small
  have more := shift_cost (a:=1+m) (b:=1+m+(p-1)*m) (by omega) (r-1)
  rw [show 1+m+(r-1)=r+m by omega,show 1+m+(p-1)*m+(r-1)=r+m+(p-1)*m by omega] at more
  have all := add_rows s f (m:=m) (b:=r+m) (by omega) bound
  rw [size] at all
  omega

end Jump
