import FourWidth.Angles
import Mathlib.Data.Fintype.Option

namespace FourWidth

variable {B I R : Type*} [CommRing R]
variable {D K : B → Type*} [∀ i, CommRing (D i)] [∀ i, CommRing (K i)]
variable {π : ∀ i, R →+* D i} {ρ : ∀ i, D i →+* K i}

def Contacts (π : ∀ i, R →+* D i) (ρ : ∀ i, D i →+* K i) : Prop :=
  ∀ i y, ρ i y = 0 → ∃ r, At π i r ∧ π i r = y

theorem raise_ratio (hf : Contacts π ρ) {i : B} {x y : R}
    (h : HasRatio (ρ i) (π i y) (π i x)) : ∃ r, At π i r ∧ π i y = π i (r*x) := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨r,hr,he⟩ := hf i u hu
  exact ⟨r,hr,by rw [map_mul,he,e]⟩

variable [Fintype B] [DecidableEq B] [∀ i, Fintype (K i)]
variable [Fintype I] [LinearOrder I]

theorem angular_bound (hf : Contacts π ρ)
    (hj : ∀ x y, (∀ i, π i x = π i y) → x = y)
    (p : ∀ i, D i) (hp : ∀ i, Parts (p i)) (c : B → ℕ) (hc : ∀ i, 0 < c i)
    (hr : ∀ i, ρ i ((p i)^(c i)) = 0) (z : I → R) :
    ∃ T : Finset I,
      T.card ≤ Fintype.card (∀ i, Option (Fin (c i) × K i)) * 3^(3^Fintype.card B) ∧
      ∀ t, Eval z t = 0 → ∃ u, Eval z u = 0 ∧ On T u ∧ t-u ∈ Generated z 4 := by
  choose f v hv using fun i => angle_data (ρ i) (hp i) (hc i) (hr i) (fun j => π i (z j))
  let col : I → (∀ i, Option (Fin (c i) × K i)) := fun j i => f i j
  apply four_bound (π := π) (v := v) (col := col) _ hj
  intro i a b he
  obtain ⟨hlt,heq⟩ := hv i a b (congrFun he i)
  refine ⟨fun h => raise_ratio hf (hlt h),?_⟩
  intro h
  apply raise_ratio hf
  rw [map_sub]
  exact heq h

end FourWidth
