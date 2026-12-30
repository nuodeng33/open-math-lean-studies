import KSFinalUsFinite

namespace KSFinal
namespace UniversalSource

open HodgeWidth

universe u
variable {ι : Type u} {α : Type*} [Finite ι] {S : Set (Vec ι)}
    {U : Submodule ℚ (RatVec ι)}

omit [Finite ι] in
theorem lift_word (sig : Signs S) {x : Vec ι} {n : ℕ} (h : Word S n x) :
    Word (complete S U) n x := by
  induction h with
  | nil => exact Word.nil
  | step hs _ ih => exact Word.step (contained U sig hs) ih

theorem source_path (c : Chamber (complete S U) α) (n : ℕ) (x : Vec ι)
    (d : c.dominant x) :
    c.Path n x ↔ ∃ (κ : Type u) (g : ι → κ) (B : Set (Vec κ)) (y : Vec κ),
      Reads S U g B ∧ Word B n y ∧ restrict g y = x :=
  (c.word_iff (complete_signs U) (full_finite U) n x d).symm.trans
    (source_iff U n x)

theorem shortest_path (sig : Signs S) (c : Chamber (complete S U) α)
    (x : Vec ι) (d : c.dominant x) (r : Reach S x) :
    ∃ k : ℕ, c.Path k x ∧
      ∀ (κ : Type u) (g : ι → κ) (B : Set (Vec κ)) (y : Vec κ) (n : ℕ),
      Reads S U g B → Word B n y → restrict g y = x → k ≤ n := by
  classical
  obtain ⟨n,h⟩ := r
  have p : ∃ k, c.Path k x :=
    ⟨n,(c.word_iff (complete_signs U) (full_finite U) n x d).mp (lift_word sig h)⟩
  refine ⟨Nat.find p,Nat.find_spec p,?_⟩
  intro κ g B y m read w eq
  exact Nat.find_min' p ((source_path c m x d).mpr ⟨κ,g,B,y,read,w,eq⟩)

theorem all_or_linear [Nonempty ι] (sig : Signs S) (ne : S.Nonempty)
    (U : Submodule ℚ (RatVec ι)) :
    (P (complete S U) = Q (complete S U) ∧ Exact (complete S U)) ∨
     ∃ (x : Vec ι) (n a b : ℕ), 0 < b ∧ Reach (complete S U) x ∧
       Fits n x ∧ b*n < a ∧ Word (complete S U) a (b • x) ∧
       ∀ (κ : Type u) (g : ι → κ) (B : Set (Vec κ)) (y : Vec κ) (k m : ℕ),
       Reads (complete S U) U g B → Word B m y → restrict g y = k • x →
       (k*n)*b+k ≤ m*b := by
  classical
  have s := complete_signs (S := S) U
  have p := complete_paired (S := S) U
  by_cases e : P (complete S U) = Q (complete S U)
  · exact .inl ⟨e,of_equality s p e⟩
  right
  let _ := (full_finite (S := S) U).fintype
  obtain ⟨x,n,a,b,h,r,f,large,v,low⟩ := gap_grows s p (ne.mono (contained U sig)) e
  refine ⟨x,n,a,b,h,r,f,large,v,?_⟩
  intro κ g B y k m read w eq
  have q := read_word U read w
  rw [idempotent U sig,eq] at q
  exact low k m q

end UniversalSource
end KSFinal
