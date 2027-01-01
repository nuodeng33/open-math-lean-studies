import FilteredFormLift

namespace FilteredForm

variable {𝕜 E T : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup T] [Module 𝕜 T]

variable (D : Frame 𝕜 E T)
variable {J I : Type*} [Fintype I] {b : Module.Basis J 𝕜 T} {w : J → ℤ}

def Raises (r : (I → E) → (I → E) → 𝕜) : Prop :=
  ∀ x y : I → E, ∀ u v : I → ℤ, (∀ i, x i ∈ D.level (u i)) →
    (∀ i, y i ∈ D.level (v i)) → 0 ≤ (∑ i, u i) + ∑ i, v i → r x y = 0

def ReadsWords (b : Module.Basis J 𝕜 T)
    (r : (I → E) → (I → E) → 𝕜) (A : Matrix (I → J) (I → J) 𝕜) : Prop :=
  ∀ i j : I → J, ∀ x y : I → E, (∀ k, x k ∈ D.carrier) → (∀ k, y k ∈ D.carrier) →
    (∀ k, D.proj (x k) = b (j k)) → (∀ k, D.form (D.proj (y k)) = b.coord (i k)) →
    r x y = 0 → A i j = 0

def wt (w : J → ℤ) (i : I → J) : ℤ := ∑ k, w (i k)

omit [Fintype I] in
theorem tuple_first (hb : Adapted D b w) (j : I → J) :
    ∃ x : I → E, (∀ k, x k ∈ D.carrier) ∧ (∀ k, x k ∈ D.level (w (j k))) ∧
      ∀ k, D.proj (x k) = b (j k) := by
  choose x hx hu using (fun k => lift_first D hb (j k))
  exact ⟨x,hx,fun k => (hu k).1,fun k => (hu k).2⟩

end FilteredForm
