import ScopeSharp

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

variable [DecidableEq I]

theorem globalLaw (hj : jordan J) (hs : selfAdj J) (h1 : 1 ∈ J) :
    (covers J ↔ tells J) ∧ (covers J ↔ strict J) ∧
    (¬covers J → (∃ x y, hidden J x y ∧
      ∀ A ∈ J, 1/4 ≤ loss x A x ∨ 1/4 ≤ loss x A y) ∧
      (∀ e : ℝ, 0 ≤ e → (costAtMost J e ↔ 1/2 ≤ e))) := by
  refine ⟨criterion hj hs h1,(strictIff hj hs h1).symm,fun hn => ?_⟩
  obtain ⟨x,y,hh⟩ := hiddenPair (mt (criterion hj hs h1).mpr hn)
  exact ⟨⟨x,y,hh,fun _ ha => bad hh ha⟩,fun e he => by
    rw [threshold hj hs h1 e he,or_iff_right hn]⟩

def balanced (n : ℕ) (i : Bool × Fin n) : ℝ := if i.1 then 1 else -1

omit [Fintype I] [DecidableEq I] in
theorem sharpContrast (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : Submodule ℝ (Matrix (Bool × Fin n) (Bool × Fin n) ℝ),
      1 ∈ S ∧ selfAdj S ∧ ¬covers S ∧ tells S ∧ ¬jordan S ∧
      (∀ e : ℝ, 0 ≤ e → (costAtMost S e ↔ 1/(2*n:ℝ) ≤ e)) := by
  have hne : NeZero n := ⟨by omega⟩
  have ht : ∀ i, |balanced n i| = 1 := by
    rintro ⟨b,i⟩
    cases b <;> norm_num [balanced]
  have hu : ∑ i, balanced n i = 0 := by
    simp [Fintype.sum_prod_type,balanced]
  have hd : 2 < Fintype.card (Bool × Fin n) := by simp; omega
  obtain ⟨h1,hs,ho,hf,_,hj⟩ := witness (balanced n) ht hu hd
  refine ⟨_,h1,hs,ho,hf,hj,fun e he => ?_⟩
  simpa using planeSharp (balanced n) ht e he

end
end SignedBlocks
