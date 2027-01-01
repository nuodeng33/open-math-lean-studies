import JpInduct

noncomputable section

open Finset Classical
namespace Jump

variable {I : Type} {s : Finset I} {w : I → Atom} {d p M : ℕ}

def fine (s : Finset I) (w : I → Atom) (p : ℕ) : Finset I :=
  s.filter fun i => ¬ p ∣ (w i).n

structure Pivot (s : Finset I) (w : I → Atom) (p M : ℕ) : Prop where
  prime : p.Prime
  large : ∃ i ∈ s, p ∣ (w i).n
  small : (fine s w p).Nonempty
  dyadic : p = 2 → ∀ i ∈ fine s w p, (w i).n = 1
  free : ¬p ∣ M
  full : ∀ i ∈ fine s w p, (w i).n ∣ M

theorem free_prod {r : Finset I} (pp : p.Prime)
    (avoid : ∀ i ∈ r, ¬ p ∣ (w i).n) : ¬ p ∣ ∏ i ∈ r, (w i).n := by
  induction r using Finset.induction_on with
  | empty => simpa using pp.not_dvd_one
  | @insert x r hx ih =>
    rw [prod_insert hx]
    intro h
    rcases pp.dvd_mul.mp h with h|h
    · exact avoid x (mem_insert_self _ _) h
    · exact ih (fun i hi => avoid i (mem_insert_of_mem hi)) h

theorem pivot (all : ¬ ∀ i ∈ s, (w i).n = 1)
    (red : ¬ ∃ p : ℕ, p.Prime ∧ ∀ i ∈ s, p ∣ (w i).n) :
    ∃ p M, Pivot s w p M := by
  have pick : ∃ p : ℕ, p.Prime ∧ (∃ i ∈ s, p ∣ (w i).n) ∧
      (p = 2 → ∀ i ∈ fine s w p, (w i).n = 1) := by
    by_cases h : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∃ i ∈ s, p ∣ (w i).n
    · obtain ⟨p,pp,h2,e⟩ := h
      exact ⟨p,pp,e,fun eq => (h2 eq).elim⟩
    have f (i : I) (hi : i ∈ s) (ne : (w i).n ≠ 1) : 2 ∣ (w i).n := by
      obtain ⟨p,pp,dp⟩ := Nat.exists_prime_and_dvd ne
      have eq : p=2 := by
        by_contra hn
        exact h ⟨p,pp,hn,i,hi,dp⟩
      exact eq ▸ dp
    push Not at all
    obtain ⟨i,hi,ne⟩ := all
    exact ⟨2,Nat.prime_two,⟨i,hi,f i hi ne⟩,fun _ j hj =>
      not_not.mp (fun h => (mem_filter.mp hj).2 (f j (mem_filter.mp hj).1 h))⟩
  obtain ⟨p,pp,ex,dy⟩ := pick
  have nh : ¬∀ i ∈ s, p ∣ (w i).n := fun e => red ⟨p,pp,e⟩
  push Not at nh
  obtain ⟨i,hi,he⟩ := nh
  exact ⟨p,_,pp,ex,⟨i,mem_filter.mpr ⟨hi,he⟩⟩,dy,
    free_prod pp (w:=w) (r:=fine s w p) (fun _ h => (mem_filter.mp h).2),
    fun _ h => dvd_prod_of_mem _ h⟩

end Jump
