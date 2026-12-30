import BeamRow
namespace Sections
open Module Submodule
noncomputable section
variable (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    [FiniteDimensional k A] {d : ℕ}

def sides (m : Ideal A) (r : ℕ) :=
  ∀ P Q : Ideal A, (∀ x ∈ P, ∀ y ∈ Q, x*y=0) → need k m P + need k m Q ≤ r

theorem vectors (m : Ideal A) {r : ℕ} (hr : sides k m r)
    (P Q : Submodule A (Fin d → A)) (hz : vanish P Q) :
    need k m P + need k m Q ≤ d*r := by
  induction d with
  | zero =>
    have hh : ∀ U : Submodule A (Fin 0 → A), need k m U=0 := by
      intro U
      have : U = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun _ _ => Subsingleton.elim _ _
      rw [this]
      have h0 : dimK k (⊥ : Submodule A (Fin 0 → A))=0 := finrank_bot _ _
      simp only [need,h0,Nat.zero_sub]
    simp [hh]
  | succ n ih =>
    have ht := ih _ _ (tail_zero hz)
    have hs := hr _ _ (opposed hz)
    have hx : need k m P ≤ need k m (leftTerms P) + need k m (leftTail P) :=
      cut k m (frontA A n) (restA A n) P front_rest
    have hy : need k m Q ≤ need k m (Q.map (restA A n)) + need k m (rightTerms Q) :=
      cut k m (restA A n) (frontA A n) Q (fun x h1 h2 => front_rest x h2 h1)
    rw [Nat.succ_mul]
    omega

end
end Sections
