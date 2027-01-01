namespace ReachFiber

def size : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n+2 => size n + size (n+1)

def length : Nat → Nat
  | 0 => 2
  | n+1 => length n + 2*size (n+1)

def balances (h : Nat) (a b : Nat → Nat) : Prop :=
  a 0=b 0 ∧ a 0=b 1 ∧ a 1=b 0 ∧
    ∀ n : Nat, n+2 ≤ h →
      b (n+2)=a n+a (n+1) ∧ a (n+2)=b n+b (n+1)

theorem entire (h : Nat) : balances h size size := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro n _
  exact ⟨size.eq_3 n,size.eq_3 n⟩

theorem forced {h : Nat} {a b : Nat → Nat} (ha : balances h a b) (i : Nat) (hi : i ≤ h) :
    a i = a 0 * size i ∧ b i = a 0 * size i := by
  match i with
  | 0 =>
    simp only [size,Nat.mul_one]
    exact ⟨trivial,ha.1.symm⟩
  | 1 =>
    simp only [size,Nat.mul_one]
    exact ⟨ha.2.2.1.trans ha.1.symm,ha.2.1.symm⟩
  | n+2 =>
    have l := forced ha n (by omega)
    have r := forced ha (n+1) (by omega)
    obtain ⟨x,y⟩ := ha.2.2.2 n hi
    rw [x,y,l.1,l.2,r.1,r.2,size.eq_3,Nat.mul_add]
    exact ⟨rfl,rfl⟩

theorem noSplit {h : Nat} {a b : Nat → Nat} (ha : balances h a b)
    (inside : a 0 ≤ size 0)
    (hne : ∃ i, i ≤ h ∧ (0 < a i ∨ 0 < b i)) :
    ∀ i, i ≤ h → a i = size i ∧ b i = size i := by
  have h0 : a 0 ≠ 0 := by
    intro hz
    obtain ⟨i,hi,hp⟩ := hne
    have hi' := forced ha i hi
    rw [hi'.1,hi'.2,hz,Nat.zero_mul] at hp
    omega
  have h1 : a 0 = 1 := by rw [size] at inside;omega
  intro i hi
  have hh := forced ha i hi
  rw [h1,Nat.one_mul] at hh
  exact hh

theorem formula (h : Nat) : length h + 2 = 2*size (h+2) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [length,show size (h+1+2) = size (h+1)+size (h+2) by rw [size.eq_3]]
    omega

theorem power (n : Nat) : 2^n ≤ size (2*n) ∧ 2^n ≤ size (2*n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,Nat.pow_succ]
    have l : size (2*n+2) = size (2*n)+size (2*n+1) := size.eq_3 _
    have r : size (2*n+2+1) = size (2*n+1)+size (2*n+2) := size.eq_3 _
    omega

theorem fullPrice (h : Nat) :
    balances h size size ∧ length h + 2 = 2*size (h+2) ∧
    2^(h/2) ≤ length h ∧
    ∀ a b : Nat → Nat, balances h a b → a 0 ≤ size 0 →
      (∃ i, i ≤ h ∧ (0 < a i ∨ 0 < b i)) →
      ∀ i, i ≤ h → a i = size i ∧ b i = size i := by
  refine ⟨entire h,formula h,?_,fun a b => noSplit⟩
  have hp := power (h/2)
  have hs : 2^(h/2) ≤ size h := by
    rcases show h=2*(h/2) ∨ h=2*(h/2)+1 by omega with hz|hz
    · rw [congrArg size hz]; exact hp.1
    · rw [congrArg size hz]; exact hp.2
  cases h with
  | zero => decide
  | succ h => rw [length]; omega

end ReachFiber
