import RelayAgain

open Module LinearMap
noncomputable section
namespace Relay

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {B : Form K V} {P : End K V} {A : Submodule K (End K V)}


def powers (P : End K V) := Submodule.span K (Set.range (fun n : ℕ => P^n))

theorem pure_power (P : End K V) (n : ℕ) : P^n ∈ powers P :=
  Submodule.subset_span ⟨n,rfl⟩

theorem has_one (P : End K V) : 1 ∈ powers P := by
  simpa using pure_power P 0

theorem times (P : End K V) : ∀ u ∈ powers P, P*u ∈ powers P := by
  intro u h
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨n,rfl⟩ := hv
    rw [← pow_succ']
    exact pure_power P _
  | zero => simp
  | add _ _ _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih

theorem swap (P : End K V) : ∀ u ∈ powers P, ∀ x, P (u x) = u (P x) := by
  intro u h
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨n,rfl⟩ := hv
    intro x
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← pow_succ',← pow_succ]
  | zero => simp
  | add _ _ _ _ h g => intro x; simp [h,g]
  | smul c _ _ ih => intro x; simp [ih]

end Relay
end
