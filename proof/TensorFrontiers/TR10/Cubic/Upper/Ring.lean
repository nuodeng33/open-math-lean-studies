module

public import TensorFrontiers.TR10.Cubic.Upper.Chosen

/-! Reading a seam directly from the two opposite signed minors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

theorem volume_row (x y z v q : Vec) (hx : eval q x = 1) (hy : eval q y = 0)
    (hz : eval q z = 0) : vol y z x * eval q v = vol y z v := by
  have he : vol y z x * eval q v =
      vol y z v * eval q x + vol v z x * eval q y + vol y v x * eval q z := by
    simp only [eval,vol,Fin.sum_univ_three]
    ring
  simpa [hx,hy,hz] using he

variable {α κ γ : Type} [Fintype α] [Fintype κ] [Fintype γ]

namespace Data

variable (D : Data α κ γ)

theorem opposite {a : γ} {i j k v : α}
    (hi : D.tag i = some a) (hj : D.tag j = some a) (hk : D.tag k = some a)
    (hv : D.tag v = none) (hij : i ≠ j) (hik : i ≠ k) :
    vol (D.θ j) (D.θ k) (D.θ i) * D.projection a i v = -vol (D.θ j) (D.θ k) (D.θ v) := by
  have hvi : v ≠ i := by intro he; rw [he,hi] at hv; contradiction
  have hx : eval (D.duals i) (D.θ i) = 1 := by simpa using D.dual.dual a i i hi hi
  have hy : eval (D.duals i) (D.θ j) = 0 := by
    simpa [Ne.symm hij] using D.dual.dual a i j hi hj
  have hz : eval (D.duals i) (D.θ k) = 0 := by
    simpa [Ne.symm hik] using D.dual.dual a i k hi hk
  simp [projection,projector,hvi,hi,volume_row _ _ _ _ _ hx hy hz]

/-- A label in the ring has oriented order (j,k,left,right). -/
def ringOfFaces {a : γ} {i j k : α} (hi : D.tag i = some a)
    (hj : D.tag j = some a) (hk : D.tag k = some a) (hij : i ≠ j) (hik : i ≠ k)
    (E : Finset κ) (left right : κ → α)
    (hs : ∀ u, u ∈ E ↔ D.p u j ≠ 0 ∧ D.p u k ≠ 0)
    (hn : ∀ u ∈ E, left u ≠ right u)
    (hl : ∀ u ∈ E, D.tag (left u) = none)
    (hr : ∀ u ∈ E, D.tag (right u) = none)
    (hcov : ∀ u ∈ E, ∀ v, D.p u v ≠ 0 → v = j ∨ v = k ∨ v = left u ∨ v = right u)
    (hwt : ∀ u ∈ E, D.c u * D.p u j * D.p u k * D.p u (left u) * D.p u (right u) = 1)
    (hfirst : ∀ u ∈ E, D.p u (left u) = vol (D.θ j) (D.θ k) (D.θ (right u)))
    (hlast : ∀ u ∈ E, D.p u (right u) = -vol (D.θ j) (D.θ k) (D.θ (left u)))
    (hp : (∑ u ∈ E, D.f a (right u) (left u)) ≠ 0) : D.RingAt a i j k where
  ring := E
  left := left
  right := right
  factor := vol (D.θ j) (D.θ k) (D.θ i)
  left_tag := hl
  right_tag := hr
  period := hp
  seam := by
    refine ⟨hs,hn,?_,hwt,?_,?_⟩
    · intro u hu v hv
      rcases hcov u hu v hv with rfl|rfl|he
      · exact Or.inl hj
      · exact Or.inl hk
      exact Or.inr he
    · intro u hu
      rw [hlast u hu]
      exact D.opposite hi hj hk (hl u hu) hij hik
    intro u hu
    rw [hfirst u hu]
    exact D.opposite hi hj hk (hr u hu) hij hik

end Data
end TensorFrontiers.TR10.Cubic.Upper
