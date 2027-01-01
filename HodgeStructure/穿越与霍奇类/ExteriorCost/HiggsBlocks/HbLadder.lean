import HbAuditMath

namespace HiggsBlocks

def Ranks (inf : Bool) (c : Fin 6) (f : ℕ → ℕ → ℕ) : Prop :=
  (∀ i < 6, profile inf i = f 0 i + f 1 i + f 2 i + f 3 i + f 4 i) ∧
  (∀ i < 6, f 1 i = f 2 ((i+c.val)%6)) ∧
  (∀ i < 6, f 3 i = f 2 ((i+6-c.val)%6)) ∧
  (∀ i < 6, f 0 i ≤ f 1 ((i+c.val)%6)) ∧
  (∀ i < 6, f 4 i ≤ f 3 ((i+6-c.val)%6)) ∧
  (∑ i ∈ Finset.range 6, f 2 i) = 8 ∧
  (∑ i ∈ Finset.range 6, f 0 i) = 2 ∧
  (∑ i ∈ Finset.range 6, f 4 i) = 2 ∧
  (inf = true → f 0 3 = 2 ∧ f 4 3 = 2)

theorem graded (i : ℕ) (c : Fin 6) :
    ((i+c.val)%6+c.val)%6 = (i+2*c.val)%6 ∧
    ((i+6-c.val)%6+6-c.val)%6 = (i+12-2*c.val)%6 := by
  omega

theorem floor_limit (inf : Bool) (c : Fin 6) (f : ℕ → ℕ → ℕ) :
    ¬ Ranks inf c f := by
  rintro ⟨eq,l,r,u,v,s,t,z,a⟩
  apply (corner inf).2.2 c (f 2) (fun i => f 0 i + f 4 i)
  refine ⟨?_,?_,s,?_,?_⟩
  · intro i hi
    rw [eq i hi,l i hi,r i hi]
    dsimp only
    omega
  · intro i hi
    have e := Nat.add_le_add (u i hi) (v i hi)
    rw [l _ (by omega), r _ (by omega), (graded i c).1, (graded i c).2] at e
    exact e
  · rw [Finset.sum_add_distrib,t,z]
  · intro j; dsimp only; rw [(a j).1,(a j).2]

end HiggsBlocks
