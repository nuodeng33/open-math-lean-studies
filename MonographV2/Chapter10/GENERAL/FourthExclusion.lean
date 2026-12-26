import ActualDependence
namespace MF01.General
open Set
noncomputable section
abbrev R4 := Fin 4 → ℝ
variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

/-- Failure of (6) in the translated independent coordinates s,t,F,G. -/
def fourthBad : Set (P₀ × R4) :=
  {w | w.2 0*w.2 1=0 ∧ w.2 2*w.2 3=0}

def fourthParam (b c:Bool) (w:P₀ × R2) : P₀ × R4 :=
  (w.1,![if b then 0 else w.2 0,if b then w.2 0 else 0,
        if c then 0 else w.2 1,if c then w.2 1 else 0])

theorem fourthParam_diff (b c:Bool) : Differentiable ℝ (fourthParam b c : P₀ × R2 → P₀ × R4) := by
  unfold fourthParam
  apply differentiable_fst.prodMk
  apply differentiable_pi.mpr
  intro j
  fin_cases j <;> cases b <;> cases c <;> simp <;> fun_prop

theorem fourth_bad_cover : HasThinCover (P₀ × R2) (fourthBad : Set (P₀ × R4)) := by
  apply hasThinCover_mono (hasThinCover_iUnion (I := Bool × Bool)
    (Z := fun bc => fourthParam bc.1 bc.2 '' (univ : Set (P₀ × R2))) ?_)
  · rintro ⟨p,u⟩ ⟨h1,h2⟩
    rcases mul_eq_zero.mp h1 with h0 | h1'
    · rcases mul_eq_zero.mp h2 with h2' | h3
      · refine mem_iUnion.mpr ⟨(true,true),⟨(p,![u 1,u 3]),mem_univ _,?_⟩⟩
        unfold fourthParam
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i
          all_goals simp
          all_goals first | exact h0.symm | exact h2'.symm
      · refine mem_iUnion.mpr ⟨(true,false),⟨(p,![u 1,u 2]),mem_univ _,?_⟩⟩
        unfold fourthParam
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i
          all_goals simp
          all_goals first | exact h0.symm | exact h3.symm
    · rcases mul_eq_zero.mp h2 with h2' | h3
      · refine mem_iUnion.mpr ⟨(false,true),⟨(p,![u 0,u 3]),mem_univ _,?_⟩⟩
        unfold fourthParam
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i
          all_goals simp
          all_goals first | exact h1'.symm | exact h2'.symm
      · refine mem_iUnion.mpr ⟨(false,false),⟨(p,![u 0,u 2]),mem_univ _,?_⟩⟩
        unfold fourthParam
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i
          all_goals simp
          all_goals first | exact h1'.symm | exact h3.symm
  · rintro ⟨b,c⟩
    exact ⟨fun _ => fourthParam b c,fun _ => univ,
      fun _ => (fourthParam_diff b c).differentiableOn,fun _ hx => mem_iUnion.mpr ⟨0,hx⟩⟩

#print axioms fourth_bad_cover
end
end MF01.General
