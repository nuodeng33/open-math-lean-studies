module

public import LogRank.RootTableSufficient

/-! A true constant sign is recovered by one contractive linear functional, independent of the feature dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

omit [Fintype Y] in
theorem Realizes.probe [Nonempty X] (h : Realizes f u z T)
    (a : ℝ) (hf : ∀ x y, Paths.signed f x y = a) :
    ∃ l : I → ℝ, l ⬝ᵥ l ≤ 1 ∧ ∀ y ∈ T, z y ⬝ᵥ l = a := by
  obtain ⟨Z,U,_,_,C,D,A,_,hc,hd,hm,he⟩ := h
  let l : I → ℝ := fun i => mean (fun x => ((A x)ᵀ *ᵥ D x) i)
  have hq (v : I → ℝ) :
      v ⬝ᵥ l = mean (fun x => (A x *ᵥ v) ⬝ᵥ D x) := by
    have hi (x : X) : (A x *ᵥ v) ⬝ᵥ D x = v ⬝ᵥ ((A x)ᵀ *ᵥ D x) := by
      rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
    simp_rw [hi]
    unfold dotProduct l
    rw [sum_out]
    exact sum_congr rfl fun i _ => (times _ _).symm
  refine ⟨l,?_,?_⟩
  · have hs (x : X) : 2*((A x *ᵥ l) ⬝ᵥ D x) ≤ Moment.test (A x) l + 1 := by
      have hp := Angle.nn (A x *ᵥ l - D x)
      rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (D x)] at hp
      unfold Moment.test
      linarith only [hd x,hp]
    have hp := PairLaw.mono hs
    rw [times,plus,PairLaw.const,← hq] at hp
    linarith only [hp,hm l]
  intro y hy
  rw [hq]
  simp only [he y hy,hc,hf,mul_one,PairLaw.const]

omit [Fintype Y] [Fintype X] in
theorem rotate (v w : I → ℝ) (M : Matrix I I ℝ) (h : M*Mᵀ = 1) :
    Mᵀ *ᵥ v ⬝ᵥ Mᵀ *ᵥ w = v ⬝ᵥ w := by
  rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,mulVec_mulVec,h,one_mulVec,
    dotProduct_comm]

end LogRank.RootTable
