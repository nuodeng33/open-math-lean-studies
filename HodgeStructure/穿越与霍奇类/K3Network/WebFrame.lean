import WebPencil
import WebResidue

namespace KSWeb
variable {K ι : Type} [Field K]

structure Data (ι K : Type) [Field K] where
  L : Pencil ι K
  J : ι → Jet K
  τ : ι → K
  w : ι → K
  ht : ∀ i, (τ i)^2=(J i).jac 0
  hw : ∀ i, (w i)^2=(J i).F
  wn : ∀ i, w i ≠ 0

namespace Data
variable (T : Data ι K)

def coord (i : ι) : K := (T.J i).coeff (T.τ i)*(T.w i)⁻¹

theorem read (v : ι → K) (hv : T.L.One v) :
    ∃ i, (∀ x y j, j ≠ i → T.L.image v x y j=0) ∧
      (∃ x y, T.L.image v x y i=T.coord i) ∧
      (T.J i).residue * T.coord i * T.coord i=1 ∧
      (T.J i).coeff (-(T.τ i))*(T.w i)⁻¹= -T.coord i := by
  obtain ⟨i,hz,hh⟩ := T.L.line v hv
  exact ⟨i,hz,hh (T.coord i),(T.J i).unitVec _ (T.ht i) _ (T.hw i) (T.wn i),
    by rw [Jet.scale_sign,neg_mul,coord]⟩

theorem frame :
    (∀ v w : ι → K, (∀ x y, T.L.image v x y=T.L.image w x y) → v=w) ∧
    (∀ v w i, (T.L.row v i).1*(T.L.row w i).2 - (T.L.row v i).2*(T.L.row w i).1=0) ∧
    (∀ i h, (T.J i).jac h ≠ 0) ∧
    (∀ i, ∃! h : K, tr ((T.J i).normal h) (T.J i).tangent=2*T.τ i ∧
        tr ((T.J i).normal h) (T.J i).tangent ^ 2=4*(T.J i).jac h) ∧
    ∀ v, T.L.One v →
      ∃ i, (∀ x y j, j ≠ i → T.L.image v x y j=0) ∧
        (∃ x y, T.L.image v x y i=T.coord i) ∧
        (T.J i).residue * T.coord i * T.coord i=1 ∧
        (T.J i).coeff (-(T.τ i))*(T.w i)⁻¹= -T.coord i := by
  exact ⟨T.L.injective,T.L.contact,fun i => (T.J i).Jnz,
    fun i => (T.J i).steer _ (T.ht i), T.read⟩

end Data
end KSWeb
