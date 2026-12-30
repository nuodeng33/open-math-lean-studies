module

public import LogRank.BracketLabel

/-! Count the strict positive traces of the whole real space on
an arbitrary set of indices, including ties. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype Y]

def traces (W : Submodule ℝ (Y → ℝ)) (S : Finset Y) : Finset (Finset Y) :=
  univ.filter fun T => ∃ v ∈ W, S ∩ region v = T

theorem trace_mem (hv : v ∈ W) (S : Finset Y) : S ∩ region v ∈ traces W S :=
  mem_filter.mpr ⟨mem_univ _,v,hv,rfl⟩

theorem trace_bound (h : finrank ℝ W ≤ k) (S : Finset Y) :
    (traces W S).card ≤ (S.card+1)^k := by
  let T := traces W S
  have hu (t : T) : ∃ v ∈ W, S ∩ region v = t.val := (mem_filter.mp t.property).2
  choose v hv he using hu
  let M := Matrix.of v
  have hh : M.rank ≤ k := by
    rw [← finrank_span_range_row]
    apply le_trans _ h
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hv i
  let z (i : Fin S.card) := (S.equivFin.symm i).val
  have hz (j : Y) (hj : j ∈ S) : ∃ i, z i = j := by
    refine ⟨S.equivFin ⟨j,hj⟩,?_⟩
    simp [z]
  have hin : Function.Injective (tag M z) := by
    intro a b hab
    apply Subtype.ext
    rw [← he a,← he b]
    ext j
    by_cases hj : j ∈ S
    · obtain ⟨i,rfl⟩ := hz j hj
      simp only [mem_inter,hj,true_and,in_region]
      exact ((mem_tag M z a i).symm.trans ((congrArg (i ∈ ·) hab).to_iff)).trans (mem_tag M z b i)
    simp [hj]
  simpa [card_image_of_injective _ hin,T] using Echo.count M z hh

end LogRank.Bracket
