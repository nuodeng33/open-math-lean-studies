import FourQuadratic
import Mathlib.Analysis.Convex.PathConnected
open Set Filter
open scoped Topology
namespace MF01.FourBoundary
noncomputable section

def corePairs : Set ((ℝ×ℝ)×(ℝ×ℝ)) :=
  {q | q.1.1*q.1.2 ≠ 0 ∨ q.2.1*q.2.2 ≠ 0}

theorem corePairs_pathConnected : IsPathConnected corePairs := by
  refine ⟨((1,1),(1,1)), by norm_num [corePairs], ?_⟩
  rintro ⟨⟨s,t⟩,⟨F,G⟩⟩ h
  change s*t ≠ 0 ∨ F*G ≠ 0 at h
  rcases h with h|h
  · have h1 : JoinedIn corePairs ((1,1),(1,1)) ((s,t),(1,1)) := by
      apply JoinedIn.ofLine (f := fun u => ((1+u*(s-1),1+u*(t-1)),(1,1)))
      · fun_prop
      · norm_num
      · simp only [one_mul]; congr <;> ring
      · rintro _ ⟨u,_,rfl⟩
        exact Or.inr (by norm_num)
    have h2 : JoinedIn corePairs ((s,t),(1,1)) ((s,t),(F,G)) := by
      apply JoinedIn.ofLine (f := fun u => ((s,t),(1+u*(F-1),1+u*(G-1))))
      · fun_prop
      · norm_num
      · simp only [one_mul]; congr <;> ring
      · rintro _ ⟨u,_,rfl⟩; exact Or.inl h
    exact h1.trans h2
  · have h1 : JoinedIn corePairs ((1,1),(1,1)) ((1,1),(F,G)) := by
      apply JoinedIn.ofLine (f := fun u => ((1,1),(1+u*(F-1),1+u*(G-1))))
      · fun_prop
      · norm_num
      · simp only [one_mul]; congr <;> ring
      · rintro _ ⟨u,_,rfl⟩; exact Or.inl (by norm_num)
    have h2 : JoinedIn corePairs ((1,1),(F,G)) ((s,t),(F,G)) := by
      apply JoinedIn.ofLine (f := fun u => ((1+u*(s-1),1+u*(t-1)),(F,G)))
      · fun_prop
      · norm_num
      · simp only [one_mul]; congr <;> ring
      · rintro _ ⟨u,_,rfl⟩; exact Or.inr h
    exact h1.trans h2

def prodSection (s t α : ℝ) : ℝ×ℝ :=
  if s ≠ 0 then (s,-α/(2*s))
  else if t ≠ 0 then (-α/(2*t),t)
  else (Real.sqrt (|α|/2),Real.sqrt (max (-α) 0/2)-Real.sqrt (max α 0/2))

theorem prodSection_continuous (s t : ℝ) : Continuous (prodSection s t) := by
  unfold prodSection
  split
  · fun_prop
  split <;> fun_prop

theorem prodSection_right (s t α : ℝ) :
    -2*(prodSection s t α).1*(prodSection s t α).2 = α := by
  unfold prodSection
  split
  · field_simp
  split
  · field_simp
  rename_i h1 h2
  rcases le_total α 0 with h|h
  · rw [abs_of_nonpos h,max_eq_left (by linarith : 0 ≤ -α), max_eq_right h, zero_div,Real.sqrt_zero,sub_zero]
    nlinarith [Real.sq_sqrt (show 0 ≤ -α/2 by linarith)]
  · rw [abs_of_nonneg h,max_eq_right (by linarith : -α ≤ 0),max_eq_left h,zero_div,Real.sqrt_zero,zero_sub]
    nlinarith [Real.sq_sqrt (show 0 ≤ α/2 by positivity)]

theorem prodSection_base (s t : ℝ) :
    prodSection s t (-2*s*t) = (s,t) := by
  unfold prodSection
  split
  · congr
    field_simp
  rename_i hs
  have hs0 : s=0 := not_ne_iff.mp hs
  split
  · simp [hs0]
  rename_i ht
  have ht0 : t=0 := not_ne_iff.mp ht
  simp [hs0,ht0]

#print axioms corePairs_pathConnected
#print axioms prodSection_right
#print axioms prodSection_base
end
end MF01.FourBoundary
