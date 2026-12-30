import ShoalPoint

namespace LocalArity
open Finset
noncomputable section
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  {ι : Type} {r : ℕ}

def extendByZero (R : Type*) [CommRing R] (S : Finset ι) [DecidableEq ι] :
    (S → R) →ₗ[R] (ι → R) where
  toFun u i := if h : i ∈ S then u ⟨i,h⟩ else 0
  map_add' u v := by
    ext i
    by_cases h : i ∈ S <;> simp [h]
  map_smul' a u := by
    ext i
    by_cases h : i ∈ S <;> simp [h]

def width (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] (r : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : (ι → R) →ₗ[R] A) (M : Ideal R), M.IsMaximal →
    pin (LinearMap.ker f) M → Fintype.card ι ≤ r

def uniform (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] (n : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : (ι → R) →ₗ[R] A),
    localRows (LinearMap.ker f) n = LinearMap.ker f

theorem localized (hw : width R A r) (f : (ι → R) →ₗ[R] A) :
    redundant (LinearMap.ker f) r := by
  classical
  intro M hM S hs
  let g := f.comp (extendByZero R S)
  have hn : ¬pin (LinearMap.ker g) M := by
    intro hp
    have hh := hw S g M hM hp
    rw [Fintype.card_coe] at hh
    exact (not_le_of_gt hs) hh
  unfold pin at hn
  push Not at hn
  obtain ⟨u,hu,i,hi⟩ := hn
  refine ⟨extendByZero R S u,hu,?_,i.val,i.property,?_⟩
  · exact fun j hj => by simp [extendByZero,hj]
  · simpa [extendByZero] using hi

theorem excess {M : Ideal R} [Fintype ι] (f : (ι → R) →ₗ[R] A) (hM : M.IsMaximal)
    (hk : pin (LinearMap.ker f) M) {n : ℕ} (hn : n ≤ Fintype.card ι) :
    let g := f.comp (recenter R ι)
    (fun _ => (1:R)) ∈ LinearMap.ker g ∧
    (fun _ => (1:R)) ∉ localRows (LinearMap.ker g) n := witness hk hM hn

theorem exact_width (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] (r : ℕ) :
    uniform R A (r+1) ↔ width R A r := by
  constructor
  · intro hu ι _ f M hM hk
    by_contra! hn
    obtain ⟨ht,hf⟩ := excess f hM hk hn
    rw [hu] at hf
    exact hf ht
  · intro hw ι _ f
    exact short_rows (localized hw f)

end
end LocalArity
