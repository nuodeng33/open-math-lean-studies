import JetPairSides

namespace EndJet
variable {K G : Type*} [AddCommGroup K] [AddCommGroup G]
variable {A : Op K G} {F : State K G → State K G} {r : ℕ}

def dual (L : Op K G) (x : (K × G) × (K × G)) : (K × G) × (K × G) :=
  ((L.b x.1.2, L.c x.1.1), (L.d x.1.1 + L.b x.2.2, L.g x.1.2 + L.c x.2.1))

theorem equations (hf : F emptySlot = emptySlot) (h : Kills A F r) (x : K) (y : G) :
    A.b (A.c x)=0 ∧ A.c (A.b y)=0 ∧
    A.d (A.b y) + A.b (A.g y) = 0 ∧ A.g (A.c x) + A.c (A.d x)=0 := by
  have h₀ := (first_pair hf h x y).1
  have h₁ := (first_pair hf h 0 y).2
  have h₂ := (first_pair hf h x 0).2
  refine ⟨h₀, ?_,second_pair hf h y,?_⟩
  · simpa using h₁
  · rw [add_comm]
    simpa using h₂

theorem transfer (hf : F emptySlot = emptySlot) (h : Kills A F r)
    (x : (K × G) × (K × G)) : dual A (dual A x) = ((0,0),(0,0)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := equations hf h x.1.1 x.1.2
  obtain ⟨ha,hb,_,_⟩ := equations hf h x.2.1 x.2.2
  simp only [dual, map_add, h₁,h₂,ha,hb,add_zero,h₃,h₄]

end EndJet
