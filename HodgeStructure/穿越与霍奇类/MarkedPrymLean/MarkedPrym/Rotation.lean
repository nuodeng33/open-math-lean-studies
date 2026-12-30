namespace MarkedPrym

section
variable {K : Type} [Lean.Grind.Field K]

theorem pair_or_triple (x y z : K) (h : x ≠ 0) :
    x+y ≠ 0 ∨ x+z ≠ 0 ∨ y+z ≠ 0 ∨ x+y+z ≠ 0 := by grind

theorem pair_final (x y z : K) (h : x ≠ 0) (ht : x+y+z=0) :
    x+y ≠ 0 ∨ x+z ≠ 0 ∨ y+z ≠ 0 := by
  have h1 := pair_or_triple x y z h
  grind

theorem odd_fixed (x y : K) (h : (2:K) ≠ 0)
    (a : -y=x) (b : x=y) : x=0 ∧ y=0 := by grind

theorem odd_neg (x y : K) (h : (2:K) ≠ 0)
    (a : -y= -x) (b : x= -y) : x=0 ∧ y=0 := by grind

theorem even_fixed (x y : K) (a : y=x) (b : x+y=y) : x=0 ∧ y=0 := by grind

theorem even_neg (x y : K) (h : (2:K)=0)
    (a : y= -x) (b : x+y= -y) : x=0 ∧ y=0 := by grind

theorem odd_bridge (x y : K) (h : (2:K) ≠ 0) :
    ∃ s t : K, -t-s=x ∧ s-t=y := by
  refine ⟨(y-x)/2, -(x+y)/2, ?_⟩
  grind

theorem even_bridge (x y : K) :
    ∃ s t : K, t-s=x ∧ s+t-t=y := by
  exact ⟨y,x+y,by grind⟩

theorem projective_ratio (a b c d u : K)
    (ha : a ≠ 0) (hu : u ≠ 0) (hc : c=u*a) (hd : d=u*b) :
    d/c=b/a := by grind

theorem anti_symplectic (a b u : K) (hn : a ≠ 0)
    (h : b/a ≠ a/b) (c : a*a=u) (d : b*b=u) : False := by grind

end

theorem gap (j d : Nat) (hj : 2 ≤ j) (hd : 2 ≤ d)
    (h : (j-1)*d ≤ 2) : j=2 ∧ d=2 := by
  have h1 := Nat.mul_le_mul_left (j-1) hd
  have h2 := Nat.mul_le_mul_right d (show 1 ≤ j-1 by omega)
  rw [Nat.one_mul] at h2
  omega

theorem tail_size (g b s : Nat) (hg : 2 ≤ g) (hb : s < b) (hs : 2 ≤ s ∧ s ≤ 3) :
    s-1 < (2*g+b-2)-(s-1) ∧
    (2*g+b-2)-(s-1)=2*g+b-s-1 := by omega

end MarkedPrym
