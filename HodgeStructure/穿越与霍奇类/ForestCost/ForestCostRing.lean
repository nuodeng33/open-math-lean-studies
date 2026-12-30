import ForestCostCircuit

namespace ForestCost

def Tours : List Bool → Bool → Bool → ℤ → ℤ → Prop
  | [], t,u,a,z => t=u ∧ a=0 ∧ z=0
  | b::l,t,u,a,z => ∃ q p r, Tours l q u p r ∧
    a = p + 1 + size (signed b (bit t) + bit q - bit b) ∧
    z = r + (2 * charge 1 b t q - signed t 1 - signed b (signed q 1))

theorem tally (l : List Bool) (t u : Bool) (a z : ℤ) :
    Tours l t u a z ↔ ∃ n, Loss l t u n ∧
      a = (l.length : ℤ)+n ∧ z=2*((l.length : ℤ)-n) := by
  induction l generalizing t a z with
  | nil => simp [Tours,Loss]
  | cons b l ih =>
    simp only [Tours,Loss,local_cost,local_read,List.length_cons]
    constructor
    · rintro ⟨q,p,r,h,f,g⟩
      obtain ⟨n,i,j,k⟩ := (ih q p r).mp h
      exact ⟨_,⟨q,n,i,rfl⟩,by omega,by omega⟩
    · rintro ⟨n,⟨q,m,k,rfl⟩,h,g⟩
      have i := (ih q _ _).mpr ⟨m,k,rfl,rfl⟩
      exact ⟨q,_,_,i,by omega,by omega⟩

theorem gap {l : List Bool} (h : follow l false = true) :
    (∀ t, Tours l t t ((l.length:ℤ)+1) (2*((l.length:ℤ)-1))) ∧
    (∀ t a z, Tours l t t a z → (l.length:ℤ)+1 ≤ a ∧ z ≤ 2*((l.length:ℤ)-1)) := by
  have no : ∀ t, follow l t ≠ t := by
    have j := flips l false
    cases l <;> intro t <;> cases t <;> simp_all
  constructor
  · intro t
    rw [tally]
    cases l with
    | nil => simp [follow] at h
    | cons b l => exact ⟨1,one_bad b l t t (no t),rfl,rfl⟩
  · intro t a z k
    obtain ⟨n,i,j,x⟩ := (tally l t t a z).mp k
    have nz : n ≠ 0 := by
      rintro rfl
      exact no t ((path _ _ _).mp i)
    omega

end ForestCost
