import KSFullBladeReadout

namespace KSBlade
open Filter Topology KSRegular KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

variable {I : Type}

variable (b : Module.Basis I ℂ (A i)) (p : V)

theorem independent : LinearIndependent (R p) (generator b p) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s r h j e
  have q := congrArg (coordinate p A i (dual b j)) h
  rw [map_sum,map_zero] at q
  simp only [map_smul,extract] at q
  rw [Finset.sum_eq_single_of_mem j e] at q
  · rw [ite_eq_left rfl] at q
    apply Subtype.ext
    change (r j).val * 1=0 at q
    rwa [mul_one] at q
  intro l _ z
  rw [ite_eq_right z,smul_zero]

theorem constantIn (x : A i) :
    constant p (simple M) x ∈ Submodule.span (R p) (Set.range (generator b p)) := by
  have h := Submodule.mem_top (R:=ℂ) (x:=x)
  rw [←b.span_eq] at h
  induction h using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨j,rfl⟩ := e
    exact Submodule.subset_span (Set.mem_range_self j)
  | zero =>
    rw [constZero]
    exact Submodule.zero_mem _
  | add _ _ _ _ a t =>
    rw [constAdd]
    exact Submodule.add_mem _ a t
  | smul _ _ _ a =>
    rw [constScale]
    exact Submodule.smul_mem _ _ a

theorem spans : ⊤ ≤ Submodule.span (R p) (Set.range (generator b p)) := by
  intro x _
  have g : constSpan p A i ≤ Submodule.span (R p) (Set.range (generator b p)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact constantIn b p y
  exact g (generated x)

def basis : Module.Basis I (R p) (piece p (simple M) A i) :=
  Module.Basis.mk (independent b p) (spans b p)

end
end KSBlade