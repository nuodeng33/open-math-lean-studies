module

public import RankCompetition.NR01.TransferScaleRank

/-! If all the entries of a nonnegative rank-one term belong
to the coefficient field, so do both factors after choosing
a suitable normalization. Their support can be retained. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r : ℕ}

def Marked (X : Fin r → Term n) := univ.filter fun l => ¬Regular 1 (X l)

def Realized (X : Fin r → Term n) := ∀ l, Over n (X l).u ∧ Over n (X l).v

lemma realize (hn : 0 < n) {a : Term n} (h : Regular 1 a) :
    ∃ b : Term n, Over n b.u ∧ Over n b.v ∧ (∀ i j, b.val i j = a.val i j) ∧
      (∀ i, b.u i = 0 ↔ a.u i = 0) ∧ ∀ j, b.v j = 0 ↔ a.v j = 0 := by
  by_cases ha : a.Live
  · obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := ha
    have hp := (a.vn j).lt_of_ne hj.symm
    let b : Term n := ⟨fun x => a.u x*a.v j,fun y => a.v y/a.v j,
      fun x => mul_nonneg (a.un x) hp.le,fun y => div_nonneg (a.vn y) hp.le⟩
    refine ⟨b,fun x => h x j,fun y => ?_,fun x y => ?_,fun x => ?_,fun y => ?_⟩
    · change RationalAt n (a.v y/a.v j)
      rw [← mul_div_mul_left _ _ hi]
      exact rational_div hn (h i y) (h i j)
    · simp only [Term.val,b]
      field_simp
    · simp [b,hj]
    simp [b,hj]
  let f := fun x : ℝ => if x = 0 then (0:ℝ) else 1
  have h₁ (x) : 0 ≤ f x := by unfold f;split <;> norm_num
  have h₂ (x) : RationalAt n (f x) := by
    unfold f
    split
    · exact rational_zero n
    exact rational_one n
  let b : Term n := ⟨f ∘ a.u,f ∘ a.v,fun _ => h₁ _,fun _ => h₁ _⟩
  refine ⟨b,fun _ => h₂ _,fun _ => h₂ _,?_,fun _ => by simp [b,f],fun _ => by simp [b,f]⟩
  intro i j
  by_cases hi : a.u i = 0
  · simp [b,f,Term.val,hi]
  have hj : a.v j = 0 := not_not.mp fun hj => ha ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  simp [b,f,Term.val,hj]

lemma Realized.regular {X : Fin r → Term n} (h : Realized X) (l : Fin r) :
    Regular 1 (X l) := fun i j => ((h l).1 i).mul ((h l).2 j)

end RankCompetition.NR01.Transfer.Scale
