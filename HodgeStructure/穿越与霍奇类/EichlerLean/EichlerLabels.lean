import EichlerPlane
import Mathlib.Data.Fintype.Option

namespace EichlerPlane
open Finset
noncomputable section

variable {I R M : Type*} [Fintype I] [CommRing R] [AddCommGroup M] [Module R M]
    {B : M →ₗ[R] M →ₗ[R] R} {Q : M → R} {v : I → M}

def marks (v : I → M) (t : R) : Option I → Space R M
  | some i => (v i,0,0)
  | none => (-(∑ i, v i),t,0)

variable [DecidableEq I]

def Dual (B : M →ₗ[R] M →ₗ[R] R) (v : I → M) :=
  ∀ j, ∃ w, ∀ i, B (v i) w = if i = j then 1 else 0

theorem fixed (h : Polar Q B) {w : M} {i j : I}
    (hw : ∀ a, B (v a) w = if a = j then 1 else 0) (he : i ≠ j) :
    iso h w (marks v 0 (some i)) = marks v 1 (some i) := by
  change shift B w (Q w) _ = _
  simp [shift,marks,hw,he]

theorem compensated (h : Polar Q B) {w : M} {j : I}
    (hw : ∀ a, B (v a) w = if a = j then 1 else 0) :
    iso h w (marks v 0 none) = marks v 1 none := by
  change shift B w (Q w) _ = _
  simp [marks,shift,hw]

theorem all_but (h : Polar Q B) (hd : Dual B v) (o : Option I) :
    ∃ T : Space R M ≃ₗ[R] Space R M, (∀ x, form Q (T x) = form Q x) ∧
      ∀ i, i ≠ o → T (marks v 0 i) = marks v 1 i := by
  cases o with
  | none =>
    refine ⟨LinearEquiv.refl _ _,fun _ => rfl,?_⟩
    intro i hi
    cases i
    · exact (hi rfl).elim
    · rfl
  | some j =>
    obtain ⟨w,hw⟩ := hd j
    refine ⟨iso h w,isometry h w,?_⟩
    intro i hi
    cases i with
    | none => exact compensated h hw
    | some t => exact fixed h hw (fun e => hi (congrArg _ e))

theorem any_word (h : Polar Q B) (hd : Dual B v)
    {J : Type*} (word : J → Option I) (omitted : ∃ o, ∀ j, word j ≠ o) :
    ∃ T : Space R M ≃ₗ[R] Space R M, (∀ x, form Q (T x) = form Q x) ∧
      ∀ j, T (marks v 0 (word j)) = marks v 1 (word j) := by
  obtain ⟨o,no⟩ := omitted
  obtain ⟨T,p,q⟩ := all_but h hd o
  exact ⟨T,p,fun j => q _ (no j)⟩

end
end EichlerPlane
