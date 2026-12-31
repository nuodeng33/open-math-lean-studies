import SymCostWires

namespace SymCost

/-- Scalar multiplicities, forward and reverse exterior factors,
    oriented toward the larger number of forward factors. -/
structure Diagram (D k : ℕ) where
  M : ℕ
  N : ℕ
  T : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  size : 10*M + 45*N + T ≤ D
  length : u + v + w + (a + b + c) ≤ k
  odd : (u + v + w + (a + b + c)) % 2 = 1
  orientation : a + b + c ≤ u + v + w
  weight : 2*u + v + 5*(a+b+c) = 2*a + b + 5*(u+v+w)
  single : M = 0 → v+b = 0
  double : N = 0 → u+a = 0
  scalar : w ≤ T ∧ c ≤ T
  routing : Wires M N u a b

variable {D k : ℕ}

theorem first_gap (d : Diagram D k) (hk : k ≤ 9) :
    d.u+d.v+d.w = (d.a+d.b+d.c)+1 ∧ 2*d.u+d.v = 2*d.a+d.b+5 ∧
      1 ≤ d.M := by
  have ho := d.odd
  have hw := d.weight
  have he := d.orientation
  have hl := d.length
  have hs := d.single
  omega

theorem two_slot_bound (d : Diagram D k) (hk : k ≤ 9) :
    5+d.w ≤ d.N+(d.u+d.v+d.w) := by
  obtain ⟨_,hw,_⟩ := first_gap d hk
  have hi := wires_bound d.routing
  omega

theorem nine_lower (d : Diagram D 9) : 14 ≤ D := by
  obtain ⟨h1,h2,h3⟩ := first_gap d le_rfl
  have hs := d.size
  have hz := d.double
  have he := d.scalar
  omega

theorem five_lower (d : Diagram D 5) : 101 ≤ D := by
  obtain ⟨h1,h2,h3⟩ := first_gap d (by decide)
  have h4 := two_slot_bound d (by decide)
  have hs := d.size
  have hl := d.length
  have he := d.scalar
  omega

theorem seven_lower (d : Diagram D 7) : 57 ≤ D := by
  obtain ⟨h1,h2,h3⟩ := first_gap d (by decide)
  have h4 := two_slot_bound d (by decide)
  have hs := d.size
  have hl := d.length
  have he := d.scalar
  by_contra! hh
  have hn : d.N=1 := by omega
  have hw := d.routing
  rw [hn] at hw
  have ht : d.u=1+2*d.a+d.b := by omega
  have hc := tight_single_copy hw ht
  omega

theorem three_lower (d : Diagram D 3) : 126 ≤ D := by
  obtain ⟨h1,h2,h3⟩ := first_gap d (by decide)
  have hl := d.length
  omega

/-- In total dimension below 126 a triple orbit leaves only scalar weights.
    u and a count the two orientations of the triple, w and c the constants. -/
theorem triple_impossible (u a w c : ℕ) (hs : u+w+(a+c) ≤ 3)
    (ho : (u+w+(a+c)) % 2 = 1) (hh : a+c ≤ u+w)
    (hw : 3*u+5*(a+c) = 3*a+5*(u+w)) : False := by omega

theorem width_ledger :
    Nat.choose 10 1 = 10 ∧ Nat.choose 10 2 = 45 ∧ Nat.choose 10 3 = 120 ∧
    Nat.choose 10 4 = 210 ∧ Nat.choose 10 5 = 252 ∧
    120+10>125 ∧ 2*125 < Nat.choose 10 5 := by decide

def no_wires : Wires 1 0 0 0 0 where
  col := Fin.elim0
  neg := Fin.elim0
  atSlot := fun _ => none
  empty := fun i => Fin.elim0 i
  exchange := fun _ _ i => Fin.elim0 i

theorem one_covector (c d : Cov 0 1) : c = d := by
  rcases c with c|c
  · exact Fin.elim0 c.1
  rcases d with d|d
  · exact Fin.elim0 d.1
  exact congrArg Sum.inr (Subsingleton.elim _ _)

def seven_wires : Wires 1 1 2 0 1 where
  col := fun _ => 0
  neg := fun _ => 0
  atSlot := fun _ => some 0
  empty := by
    intro i j hi hj _
    have a : i ≠ 0 := fun e => hi (.inr 0) (by rw [e])
    have b : j ≠ 0 := fun e => hj (.inr 0) (by rw [e])
    omega
  exchange := fun c d _ _ h => (h (one_covector c d)).elim

def five_wires : Wires 1 2 3 0 1 where
  col := fun i => if i.val=2 then 1 else 0
  neg := fun _ => 0
  atSlot := fun _ => some 0
  empty := by
    intro i j hi hj e
    have a : i ≠ 0 := fun f => hi (.inr 0) (by rw [f])
    have b : j ≠ 0 := fun f => hj (.inr 0) (by rw [f])
    split at e <;> split at e <;> omega
  exchange := fun c d _ _ h => (h (one_covector c d)).elim

theorem frontier :
    (Nonempty (Diagram D 9) ↔ 14 ≤ D) ∧
    (Nonempty (Diagram D 7) ↔ 57 ≤ D) ∧
    (Nonempty (Diagram D 5) ↔ 101 ≤ D) := by
  refine ⟨⟨fun h => h.elim nine_lower,fun h => ?_⟩,
    ⟨fun h => h.elim seven_lower,fun h => ?_⟩,
    ⟨fun h => h.elim five_lower,fun h => ?_⟩⟩
  · exact ⟨⟨1,0,4, 0,5,0, 0,0,4, h, by decide,by decide,by decide,by decide,
        by decide,by decide,by decide,no_wires⟩⟩
  · exact ⟨⟨1,1,2, 2,2,0, 0,1,2, h, by decide,by decide,by decide,by decide,
        by decide,by decide,by decide,seven_wires⟩⟩
  · exact ⟨⟨1,2,1, 3,0,0, 0,1,1, h, by decide,by decide,by decide,by decide,
        by decide,by decide,by decide,five_wires⟩⟩

end SymCost
