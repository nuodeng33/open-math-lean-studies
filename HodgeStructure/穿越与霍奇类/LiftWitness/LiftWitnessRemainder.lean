import LiftWitnessTransfer

namespace LiftWitness

variable {A V R D : Type*} [AddCommGroup A] [AddCommGroup V]
    [AddCommGroup R] [AddCommGroup D] (d : Diagram A V R D)

theorem torsion_parts (h : ∀ r : R, FiniteOrder r → r = 0)
    (z : D) (hz : FiniteOrder z) : ∃ b, emit d b = z := by
  have hd : ((combine d).symm z).2 = 0 := by
    apply Subtype.ext
    apply h
    obtain ⟨n,hn,he⟩ := hz
    have hm : n • (combine d).symm z = 0 := by rw [← map_nsmul,he,map_zero]
    exact ⟨n,hn,congrArg (fun p : Parts d => (p.2 : R)) hm⟩
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective d.ch.range ((combine d).symm z).1
  refine ⟨b,(combine d).symm.injective ?_⟩
  rw [split,hb,← hd]

theorem identify (h : ∀ r : R, FiniteOrder r → r = 0)
    (z : D) (n : ℕ) (hn : 0 < n) :
    n • z = 0 ↔ ∃ b, emit d b = z ∧ ∃ x, d.ch x = n • b := by
  constructor
  · intro he
    obtain ⟨b,hb⟩ := torsion_parts d h z ⟨n,hn,he⟩
    exact ⟨b,hb,(killed d b n).mp (by rwa [hb])⟩
  · rintro ⟨b,rfl,hch⟩
    exact (killed d b n).mpr hch

theorem projected {W : Type*} [AddCommGroup W]
    (p : V →+ W) (w : W) (n : ℕ) (lift : ∀ v : V, ∃ b, n • b = v)
    (reg : ∀ a b : W, n • a = n • b → a = b) :
    (∃ b, p b = w ∧ n • emit d b = 0) ↔ ∃ x, p (d.ch x) = n • w := by
  constructor
  · rintro ⟨b,rfl,e⟩
    obtain ⟨x,hx⟩ := (killed d _ _).mp e
    exact ⟨x,by rw [hx,map_nsmul]⟩
  · rintro ⟨x,hx⟩
    obtain ⟨b,hb⟩ := lift (d.ch x)
    exact ⟨b,reg _ _ (by rw [← map_nsmul,hb,hx]),(killed d _ _).mpr ⟨x,hb.symm⟩⟩

end LiftWitness
