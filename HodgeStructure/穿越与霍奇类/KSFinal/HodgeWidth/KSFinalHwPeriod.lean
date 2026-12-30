import KSFinalHwWeyl

namespace KSFinal
namespace HodgeWidth

/-- A drop along any residue decreases the sum of a moving full period. -/
theorem period_stabilizes (f : ℕ → ℕ) (b : ℕ) (h : ∀ k, f (k+b) ≤ f k) :
    ∃ N, ∀ k ≥ N, f (k+b) = f k := by
  let total : ℕ → ℕ := fun k => ∑ i ∈ Finset.range b, f (k+i)
  have move (k : ℕ) : total (k+1) + f k = total k + f (k+b) := by
    let g : ℕ → ℕ := fun i => f (k+i)
    have e := (Finset.sum_range_succ' g b).symm.trans (Finset.sum_range_succ g b)
    simpa [g,total,add_assoc,add_comm,add_left_comm] using e
  obtain ⟨m,⟨N,rfl⟩,least⟩ := exists_minimal_of_wellFoundedLT
    (fun t => t ∈ Set.range total) ⟨total 0,0,rfl⟩
  have eq : ∀ k ≥ N, total k = total N := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      have := move k
      have := h k
      have le : total (k+1) ≤ total N := by omega
      exact le_antisymm le (least ⟨k+1,rfl⟩ le)
  refine ⟨N,fun k hk => ?_⟩
  have a := move k
  rw [eq k hk, eq (k+1) (by omega)] at a
  omega

variable {ι : Type*} {S : Set (Vec ι)} {x : Vec ι}

/-- A shortest word for each multiple, exposed as an existential assertion
so the statement does not postulate a solver. -/
theorem minimum_costs (r : Reach S x) :
    ∃ f : ℕ → ℕ, ∀ k, Word S (f k) (k • x) ∧
      ∀ n, Word S n (k • x) → f k ≤ n := by
  classical
  have exists_w (k : ℕ) : ∃ n, Word S n (k • x) := r.times k
  exact ⟨fun k => Nat.find (exists_w k), fun k =>
    ⟨Nat.find_spec (exists_w k), fun _ h => Nat.find_min' (exists_w k) h⟩⟩

theorem eventual_linear [Fintype S] (r : Reach S x) :
    ∃ (a b N : ℕ) (f : ℕ → ℕ), 0 < b ∧
      (∀ k, Word S (f k) (k • x) ∧ ∀ n, Word S n (k • x) → f k ≤ n) ∧
      (∀ k, k*a ≤ f k*b) ∧ f b = a ∧
      (∀ k ≥ N, f (k+b) = f k + a) := by
  obtain ⟨a,b,hb,q,low⟩ := ray_minimum r
  obtain ⟨f,exactf⟩ := minimum_costs r
  have l (k : ℕ) := low k _ (exactf k).1
  have high (k : ℕ) : f (k+b) ≤ f k + a := by
    apply (exactf _).2
    rw [add_smul]
    exact (exactf k).1.plus q
  let d : ℕ → ℕ := fun k => f k*b - k*a
  have h (k : ℕ) : d (k+b) ≤ d k := by
    have upper := Nat.mul_le_mul_right b (high k)
    rw [Nat.add_mul] at upper
    unfold d
    rw [Nat.add_mul,Nat.mul_comm b a]
    omega
  obtain ⟨N,eq⟩ := period_stabilizes d b h
  refine ⟨a,b,N,f,hb,exactf,l,?_,?_⟩
  · have p := l b
    rw [Nat.mul_comm b a] at p
    exact le_antisymm ((exactf b).2 _ q) (Nat.le_of_mul_le_mul_right p hb)
  intro k hk
  have e := eq k hk
  have := l k
  have z := l (k+b)
  unfold d at e
  rw [Nat.add_mul,Nat.mul_comm b a] at z e
  apply Nat.eq_of_mul_eq_mul_right hb
  rw [Nat.add_mul]
  omega

end HodgeWidth
end KSFinal
