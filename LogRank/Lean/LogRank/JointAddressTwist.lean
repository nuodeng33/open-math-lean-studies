module

public import LogRank.JointAddressTags

/-! When masks record both indices, each factor can use the opposite index to correct the sign. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

open BlockTilt
variable [Fintype I] [Fintype J] [Fintype L] [Fintype M]
  {P : Matrix X I ℝ} {Q : Matrix Y J ℝ} {F : X → Y → ℝ}

theorem twist (hl : Lift F P Q t)
    (u : X → L) (v : Y → M) (a : X → M → ℝ) (b : Y → L → ℝ)
    (ha : ∀ x j, (a x j)^2 = 1) (hb : ∀ y i, (b y i)^2 = 1) :
    Lift (fun i y => a i (v y) * b y (u i) * F i y) (marked u P) (marked v Q) t := by
  obtain ⟨Z,_,A,B,hA,hB,he⟩ := hl
  refine ⟨Z × L × M,inferInstance,
    fun i => Matrix.of fun j => a i (v j) • tensor (A i j) (tensor (tag u i) (tag v j)),
    fun y => Matrix.of fun x => b y (u x) • tensor (B y x) (tensor (tag u x) (tag v y)),
    ?_,?_,?_⟩
  · intro i j
    change (a i (v j) • tensor (A i j) _) ⬝ᵥ (a i (v j) • tensor (A i j) _) ≤ _
    rw [sq_smul,ha,mul_dot,mul_dot,tag_dot,tag_dot,ite_eq_left rfl,ite_eq_left rfl,
      one_mul,one_mul,mul_one]
    exact hA i j
  · intro y x
    change (b y (u x) • tensor (B y x) _) ⬝ᵥ (b y (u x) • tensor (B y x) _) ≤ _
    rw [sq_smul,hb,mul_dot,mul_dot,tag_dot,tag_dot,ite_eq_left rfl,ite_eq_left rfl,
      one_mul,one_mul,mul_one]
    exact hB y x
  intro i y j x
  change (a i (v j) • tensor (A i j) _) ⬝ᵥ (b y (u x) • tensor (B y x) _) = _
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_dot,mul_dot,tag_dot,
    tag_dot,marked_dot,marked_dot,he]
  by_cases h : u x = u i
  · by_cases g : v j = v y
    · simp only [h,g,ite_true]
      ring
    simp [g]
  simp [h,Ne.symm h]

end LogRank.JointAddress
