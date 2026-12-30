namespace MarkedTwist

def mark : Nat → Nat
  | 1 => 0
  | 2 => 552264081209389
  | 3 => 373475012963355
  | 4 => 711131215211755
  | 5 => 536781095159424
  | 6 => 216628157490392
  | _ => 0

def choose : Nat → Nat → Nat × Nat
  | 1, 2 => (1051, 90001)
  | 1, 3 => (23, 223)
  | 1, 4 => (53, 2657)
  | 1, 5 => (131, 347)
  | 1, 6 => (457, 1709)
  | 2, 3 => (29, 8087)
  | 2, 4 => (1483, 65147)
  | 2, 5 => (977, 1093)
  | 2, 6 => (11, 67)
  | 3, 4 => (31, 587)
  | 3, 5 => (8111, 59863)
  | 3, 6 => (3691, 15083)
  | 4, 5 => (17, 887)
  | 4, 6 => (19, 239)
  | 5, 6 => (47, 167)
  | _, _ => (0,0)

def pair (i j : Nat) : Prop := 1 ≤ i ∧ i < j ∧ j ≤ 6

def prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ a b, a*b=p → a=1 ∨ b=1

def checkPrime (p : Nat) : Bool :=
  2 ≤ p && p ≤ 90001 && (List.range 301).all (fun a => a < 2 || p ≤ a || p%a != 0)

theorem prime_ok (p : Nat) (h : checkPrime p = true) : prime p := by
  unfold checkPrime at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨lp,hp⟩,test⟩ := h
  refine ⟨lp,?_⟩
  have notsmall (a b : Nat) (eq : a*b=p) (am : a ≥ 2) (bm : b ≥ 2) : a ≥ 301 := by
    apply Nat.le_of_not_lt
    intro bad
    have t := List.all_eq_true.mp test a (List.mem_range.mpr bad)
    have ma : p%a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,eq.symm⟩
    have lt : a < p := by
      have k := Nat.mul_le_mul_left a bm
      omega
    simp [Nat.not_le_of_gt lt,ma, Nat.not_lt_of_ge am] at t
  intro a b h
  by_cases la : a < 2
  · have n : a ≠ 0 := by intro ha; subst a; simp at h; omega
    omega
  by_cases lb : b < 2
  · have n : b ≠ 0 := by intro hb; subst b; simp at h; omega
    omega
  have big := Nat.mul_le_mul (notsmall a b h (by omega) (by omega))
      (notsmall b a (by rw [Nat.mul_comm,h]) (by omega) (by omega))
  omega

def isolated (i j p : Nat) : Prop :=
    prime p ∧ mark i % p = mark j % p ∧ mark i % (p*p) ≠ mark j % (p*p) ∧
    ∀ k l, pair k l → mark k % p = mark l % p → k=i ∧ l=j

def testPrime (i j p : Nat) : Bool :=
    checkPrime p && mark i % p == mark j % p && mark i % (p*p) != mark j % (p*p) &&
    (List.range 7).all (fun k => (List.range 7).all (fun l =>
      k < 1 || l ≤ k || mark k % p != mark l % p || (k == i && l == j)))

theorem iso_ok (i j p : Nat) (h : testPrime i j p = true) : isolated i j p := by
  unfold testPrime at h
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨hp,he⟩,hn⟩,hks⟩ := h
  refine ⟨prime_ok _ hp,he,hn,?_⟩
  intro k l hp he
  unfold pair at hp
  have hkl := List.all_eq_true.mp hks k (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp hkl l (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at t
  omega

def testPair (i j : Nat) : Bool :=
    let (p,q) := choose i j
    i < 1 || j ≤ i || (p != q && testPrime i j p && testPrime i j q)

set_option maxHeartbeats 900000 in
set_option maxRecDepth 8000 in
theorem finite_check : (List.range 7).all (fun i =>
    (List.range 7).all (testPair i)) = true := by
  decide +kernel

theorem witness (i j : Nat) (h : pair i j) :
    ∃ p q : Nat, p ≠ q ∧ isolated i j p ∧ isolated i j q := by
  unfold pair at h
  have hx := List.all_eq_true.mp finite_check i (List.mem_range.mpr (by omega))
  have hy := List.all_eq_true.mp hx j (List.mem_range.mpr (by omega))
  unfold testPair at hy
  obtain ⟨p,q,hw⟩ : ∃ p q, choose i j = (p,q) := ⟨_,_,rfl⟩
  simp only [hw,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at hy
  have t : (p ≠ q ∧ testPrime i j p = true) ∧ testPrime i j q = true := hy.resolve_left (by omega)
  exact ⟨p,q,t.1.1,iso_ok _ _ _ t.1.2,iso_ok _ _ _ t.2⟩

theorem every_prime (ell i j : Nat) (h : pair i j) :
    ∃ p, p ≠ ell ∧ isolated i j p := by
  obtain ⟨p,q,hpq,A,B⟩ := witness i j h
  by_cases t : p = ell
  · exact ⟨q,by omega,B⟩
  · exact ⟨p,t,A⟩

end MarkedTwist
