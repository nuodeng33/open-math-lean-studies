import LiftWitnessWeights

namespace LiftWitness

variable {D G I : Type*} [AddCommGroup D] [AddCommGroup G] (r : Reading D G I)

variable {A V R : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] (d : Diagram A V R D)

theorem general_input {W : Type*} [AddCommGroup W]
    (p : V →+ W) (w : W)
    (div : ∀ n : ℕ, 0 < n → ∀ v : V, ∃ b, n • b = v)
    (reg : ∀ n : ℕ, 0 < n → ∀ a b : W, n • a = n • b → a = b) :
    (∃ b, p b = w ∧ Few r.step (emit d b)) ↔
      ∃ n : ℕ, 0 < n ∧ ∃ x, p (d.ch x) = n • w := by
  constructor
  · rintro ⟨b,hp,hf⟩
    obtain ⟨n,hn,he⟩ := (few_iff r _).mp hf
    exact ⟨n,hn,(projected d p w n (div n hn) (reg n hn)).mp ⟨b,hp,he⟩⟩
  · rintro ⟨n,hn,hx⟩
    obtain ⟨b,hp,he⟩ := (projected d p w n (div n hn) (reg n hn)).mpr hx
    exact ⟨b,hp,(few_iff r _).mpr ⟨n,hn,he⟩⟩

theorem fixed_input {W : Type*} [AddCommGroup W]
    (p : V →+ W) (s : W →+ V)
    (right : ∀ w, p (s w) = w)
    (descend : ∀ x, ∃ y, d.ch y = s (p (d.ch x))) (w : W) :
    Few r.step (emit d (s w)) ↔
      ∃ n : ℕ, 0 < n ∧ ∃ x, p (d.ch x) = n • w := by
  rw [finite_criterion]
  constructor
  · rintro ⟨n,hn,x,hx⟩
    exact ⟨n,hn,x,by rw [hx,map_nsmul,right]⟩
  · rintro ⟨n,hn,x,hx⟩
    obtain ⟨y,hy⟩ := descend x
    exact ⟨n,hn,y,by rw [hy,hx,map_nsmul]⟩

end LiftWitness
