import ForestCostEdge

namespace ForestCost

inductive Tree where
  | point (c : ℤ)
  | link (f g : Tree) (w : ℕ) (b : Bool)

structure Pair where
  cost : ℤ
  rest : ℤ

def attach (p q : Pair) (w : ℕ) (b : Bool) (x : ℤ) : Pair :=
  ⟨p.cost + q.cost + w + size (q.rest + signed b x), p.rest + x⟩

def pick : Tree → Pair
  | .point c => ⟨0,c⟩
  | .link f g w b => attach (pick f) (pick g) w b (adjusted b w (pick g).rest)

def Plan : Tree → Pair → Prop
  | .point c, p => p = ⟨0,c⟩
  | .link f g w b, p =>
    ∃ u v x, Plan f u ∧ Plan g v ∧ 0 ≤ x ∧ x ≤ (w:ℤ) ∧ p = attach u v w b x

def See : Tree → Bool → ℤ → Prop
  | .point c, s, z => z = signed s c
  | .link f g w b, s, z =>
    ∃ j k t, See f s j ∧ See g t k ∧ z = j + k + charge w b s t

def price (p : Pair) := p.cost + size p.rest

theorem distribute (s : Bool) (a x : ℤ) :
    signed s (a+x) = signed s a + signed s x := by
  cases s <;> simp [signed]
  omega

theorem built (f : Tree) : Plan f (pick f) := by
  induction f with
  | point => rfl
  | link f g w b h k =>
    have u := valid w b (pick g).rest
    exact ⟨_,_,_,h,k,u.1,u.2,rfl⟩

theorem observation {f : Tree} {s : Bool} {z : ℤ} {p : Pair}
    (a : See f s z) (h : Plan f p) : z ≤ p.cost + signed s p.rest := by
  induction f generalizing s z p with
  | point c =>
    simp only [See] at a
    simp only [Plan] at h
    subst p
    simp [a]
  | link f g w b ih jh =>
    obtain ⟨j,k,t,r,l,e⟩ := a
    obtain ⟨u,v,x,i,d,hx,hw,y⟩ := h
    have a₁ := ih r i
    have a₂ := jh l d
    have a₃ := bound w b s t v.rest x hx hw
    rw [y]
    simp only [attach]
    rw [distribute]
    omega

theorem attain (f : Tree) (s : Bool) :
    See f s ((pick f).cost + signed s (pick f).rest) := by
  induction f generalizing s with
  | point c => simp [See,pick]
  | link f g w b ih jh =>
    obtain ⟨t,r⟩ := respond w b s (pick g).rest
    refine ⟨_,_,t,ih s,jh t,?_⟩
    simp only [pick,attach]
    rw [distribute]
    omega

end ForestCost
