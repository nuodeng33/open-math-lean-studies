module

public import Specialization.Main

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

variable {K : Type} [Field K] {R : Subring K} {I : Ideal R}
  {M : Submodule R K} {H : Finset K} {z : K} {O : ValuationSubring K}

structure Point (M : Submodule R K) (I : Ideal R) (O : ValuationSubring K) (z : K) : Prop where
  above : Extension R I O
  member : z ∈ M
  nz : z ≠ 0
  into : ∀ w ∈ M, w/z ∈ O

structure Cover (M : Submodule R K) (I : Ideal R) (H : Finset K) : Prop where
  inside : ∀ h ∈ H, h ∈ M
  cover : ∀ O z, Point M I O z → ∃ h ∈ H, h/z ∉ O.nonunits

lemma covers {ι : Type} [Fintype ι] (x : ι → K) (I : Ideal R)
    (eq : M = span R (Set.range x)) [DecidableEq K] :
    Cover M I (Finset.univ.image x) := by
  constructor
  · intro a h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    rw [eq]
    exact subset_span (Set.mem_range_self _)
  intro O z point
  by_contra! all
  have small : ∀ w ∈ M, w/z ∈ O.nonunits := by
    rw [eq]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y mem =>
      obtain ⟨i,rfl⟩ := mem
      exact all _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    | zero => rw [zero_div];exact O.nonunits.zero_mem
    | add a b _ _ ha hb => rw [add_div];exact O.nonunits.add_mem ha hb
    | smul a b _ hb =>
      change (a:K)*b/z ∈ O.nonunits
      rw [mul_div_assoc]
      exact small_mul (point.above.base a.property) hb
  have bad := small z point.member
  rw [div_self point.nz] at bad
  exact unit_survives O bad

lemma reduced {ι : Type} [Finite ι] {x : ι → K}
    (eq : M = span R (Set.range x)) (small : I ≤ Ring.jacobson R) (h : Cover M I H) :
    ∃ n : ℕ, M^(n+1) ≤ span R (H : Set K)*M^n := by
  by_contra no
  have sub : span R (H : Set K) ≤ M :=
    span_le.mpr (fun a ha => h.inside _ ha)
  obtain ⟨B,i,ext,nz,int,van⟩ := projective x eq sub small no
  have mem : x i ∈ M := by rw [eq];exact subset_span (Set.mem_range_self _)
  obtain ⟨w,hw,unit⟩ := h.cover B (x i) ⟨ext,mem,nz,int⟩
  exact unit (van w (subset_span hw))

end
end MultiplicationBudget.ProjectiveSections
