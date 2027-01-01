namespace ReachGap

theorem telescope (f : Nat → Nat) (h n : Nat)
    (hb : ∀ i : Nat, i < n → h*(f i-f (i+1)) < f 0) :
    0 < n → h*f 0 < h*f n + n*f 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro _
    have h0 := hb n (Nat.lt_succ_self n)
    rw [Nat.mul_sub] at h0
    rw [Nat.succ_mul]
    by_cases eq : n=0
    · subst n
      simp only [Nat.zero_mul] at *
      omega
    · have h1 := ih (fun i hi => hb i (by omega)) (by omega)
      omega

theorem largest (f : Nat → Nat) (l : Nat) (hl : 0 < l) (hf : f l=0) :
    ∃ i, i<l ∧ f 0 ≤ l*(f i-f (i+1)) := by
  apply Classical.byContradiction
  intro h
  have h0 : ∀ i : Nat, i < l → l*(f i-f (i+1)) < f 0 :=
    fun i hi => Nat.lt_of_not_ge (fun hg => h ⟨i,hi,hg⟩)
  have h1 := telescope f l l h0 hl
  rw [hf,Nat.mul_zero] at h1
  omega

theorem cross (a b c d q : Nat) (h1 : a+d ≤ q+1) (h2 : b+c ≤ q+1) :
    a+b+c+d ≤ 2*(q+1) ∧
    (a+b+c+d=2*(q+1) → a+d=q+1 ∧ b+c=q+1 ∧ (a:Int)-c=(b:Int)-d) := by omega

theorem unique (a b c d q : Nat) (h : 2*(q+1)<a+b+c+d) :
    ¬(a+d≤q+1 ∧ b+c≤q+1) := by
  intro hh
  have := cross a b c d q hh.1 hh.2
  omega

end ReachGap
