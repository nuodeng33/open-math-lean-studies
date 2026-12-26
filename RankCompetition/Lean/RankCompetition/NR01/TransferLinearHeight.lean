module

public import RankCompetition.NR01.TransferLinearParts

/-! A linear objective distinguishes the changes of the summand
and is recovered at each position from its two incident entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open Odd.Gon Feedback

variable {n : ℕ} {M : Fin n → Fin n → ℝ}

lemma adjacent_basis (hn : 3 ≤ n) (i : Fin n) (s : ℝ) :
    ∃ g h : ℝ, ∀ a b : ℝ,
      a+s*b = g*(a*cos (ray i)+b*sin (ray i)) +
        h*(a*cos (ray (after i))+b*sin (ray (after i))) := by
  let x := ray i
  let y := ray (after i)
  have hp : 0 < sin (y-x) := by
    unfold y x
    rw [sin_after,sub_self,zero_add]
    exact sin_step hn
  refine ⟨(sin y - s*cos y)/sin (y-x),(s*cos x - sin x)/sin (y-x),?_⟩
  intro a b
  change _ = _ * (a*cos x + b*sin x) + _ * (a*cos y + b*sin y)
  field_simp
  rw [sin_sub]
  ring

lemma LinearPart.objective (h : LinearPart M) (hn : 3 ≤ n) :
    ∃ f : Fin n → ℝ, Set.InjOn f (changes M) ∧
      ∀ i, ∃ a b : ℝ, ∀ j, f j - f i = a*M j i + b*M j (after i) := by
  let j₀ : Fin n := ⟨0,by omega⟩
  choose a b he using fun i => h.harmonic i j₀
  let bad := fun ij : Fin n × Fin n => (a ij.2-a ij.1)/(b ij.1-b ij.2)
  obtain ⟨s,hs⟩ := (Set.finite_range bad).exists_notMem
  refine ⟨fun i => a i+s*b i,?_,?_⟩
  · intro i hi j hj hh
    change a i + s*b i = a j + s*b j at hh
    by_cases h₀ : b i = b j
    · apply h.distinct hn hi hj
      ext k
      have ha : a i = a j := by rw [h₀] at hh;linarith
      have h₁ := he i k
      rw [h₀,ha] at h₁
      linarith only [h₁,he j k]
    apply (hs ⟨(i,j),?_⟩).elim
    exact (div_eq_iff (sub_ne_zero.mpr h₀)).mpr (by dsimp;linarith)
  intro i
  obtain ⟨g,d,hg⟩ := adjacent_basis hn i s
  refine ⟨g,d,?_⟩
  intro j
  have hh (k) : M j k - M i k =
      (a j-a i)*cos (ray k)+(b j-b i)*sin (ray k) := by
    linear_combination he j k - he i k
  have hh₀ := hh i
  have hh₁ := hh (after i)
  rw [h.center,sub_zero] at hh₀
  rw [h.right,sub_zero] at hh₁
  rw [hh₀,hh₁,← hg]
  ring

end RankCompetition.NR01.Transfer
