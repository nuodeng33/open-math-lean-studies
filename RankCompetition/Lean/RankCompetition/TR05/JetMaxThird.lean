module

public import RankCompetition.TR05.JetMaxShort

/-!
For a three-mode complement, the ordinary tangent positions requested
by a largest factor always fit in one of the paired projections.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.MaxAxis

variable {a b c r u D : ℕ}

theorem enough (hw : (r-1)*D < a*b*c) {k : ℕ} (he : a*b*c ≤ k*D) :
    r ≤ k := by
  have := Nat.lt_of_mul_lt_mul_right (hw.trans_le he)
  omega

theorem binary (hb : 2 ≤ b) (hbc : b ≤ c) (hd : D+3 = 2+b+2*c)
    (hw : (r-1)*D < 2*b*c) : Choice 2 b c r := by
  have hr : r ≤ b := enough hw (by
    nlinarith only [Nat.mul_le_mul_left b (by omega : 2*c ≤ D)])
  exact Or.inr (Or.inl ⟨b,le_rfl,hbc,by simpa,by omega⟩)

theorem ternary (hb : 3 ≤ b) (hbc : b ≤ c) (hd : D+3 = 3+b+2*c)
    (hw : (r-1)*D < 3*b*c) : Choice 3 b c r := by
  have hr : r ≤ c := enough hw (by
    nlinarith only [Nat.mul_le_mul_left c (by omega : 3*b ≤ D)])
  by_cases ht : r ≤ c/2*2
  · have hs : r ≤ 2*b-1 := enough hw (by
      nlinarith only [Nat.mul_le_mul_right c hb,Nat.mul_le_mul_left (2*b-1)
        (show 2*c ≤ D by omega),congrArg (fun w => w*c) (show 2*b-1+1=2*b by omega)])
    exact Or.inl ⟨2,by decide,by omega,ht,by simp;omega⟩
  have hl : c ≤ b+1 := by
    by_contra! h
    have h' : r ≤ c-1 := enough hw (by
      nlinarith only [Nat.mul_le_mul_left c (by omega : b+2 ≤ c),
        hbc,congrArg (fun w => w*D) (show c-1+1=c by omega),
        congrArg (fun w => w*c) hd,hd])
    omega
  rcases (show c = b ∨ c = b+1 by omega) with he|he
  · exact Or.inl ⟨3,le_rfl,hb,by omega,by simp;omega⟩
  exact Or.inr (Or.inr ⟨3,le_rfl,by omega,by omega,by simp;omega⟩)

theorem even_ready (ha : 2*u ≤ a) (hb : a ≤ b) (hr : r ≤ c/2*(2*u))
    (he : r+u*(a+b-2) ≤ a*b) : Ready a b c r (2*u) := by
  refine ⟨ha,ha.trans hb,hr,?_⟩
  rw [show 2*u/2=u by omega]
  by_cases h : u = 0
  · subst u;simpa using he
  obtain ⟨x,hx⟩ : ∃ x, a=2*u+x := ⟨a-2*u,by omega⟩
  obtain ⟨y,hy⟩ : ∃ y, b=2*u+y := ⟨b-2*u,by omega⟩
  rw [hx,hy,show 2*u+x-2*u=x by omega,show 2*u+y-2*u=y by omega]
  rw [hx,hy] at he
  have hs : (2*u+x+(2*u+y)-2)+2=2*u+x+(2*u+y) := by omega
  have ht : u*(2*u+x+(2*u+y)-2)+2*u=u*(2*u+x+(2*u+y)) := by
    rw [mul_comm 2 u] at hs ⊢
    rw [← mul_add,hs]
  nlinarith only [he,ht]

theorem triple (ha : 2 ≤ a) (hb : a ≤ b) (hbc : b ≤ c) (hd : D+3 = a+b+2*c)
    (hr : 0 < r) (hw : (r-1)*D < a*b*c) : Choice a b c r := by
  rcases (show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with rfl|rfl|h
  · exact binary hb hbc hd hw
  · exact ternary hb hbc hd hw
  by_cases hc : c < 16
  · exact short h hb hbc hc hd hw
  obtain ⟨u,hu,h₁,h₂⟩ := pair_estimate h hb hbc (by omega) hd
    (by omega : a+b-2+2=a+b) hr hw
  exact Or.inl ⟨2*u,even_ready hu hb h₁ h₂⟩

end RankCompetition.TR05.Jet.MaxAxis
