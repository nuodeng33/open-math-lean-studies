import PhaseAction

/-! A character read directly from the support is well-defined
on the finite set of distinct translates. -/
namespace PhaseClass
open MvPolynomial PhaseAction
open scoped Classical
noncomputable section

variable {K I G : Type*} [Field K] [Group G] (θ : I → G →* K)
  (P : MvPolynomial I K) (χ : G →* K)

def compatible : Prop := ∀ g h, act θ g P = act θ h P → χ g = χ h

def word (m : I →₀ ℕ) : G →* K where
  toFun := frequency θ m
  map_one' := by simp [frequency]
  map_mul' := by
    intro x y
    simp only [frequency,map_mul,mul_pow,Finsupp.prod_mul]

def compatibleSet : Submonoid (G →* K) where
  carrier := {χ | compatible θ P χ}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := by
    intro a b ha hb g h e
    change compatible θ P a at ha
    change compatible θ P b at hb
    simp [ha g h e,hb g h e]

theorem generated (hh : χ ∈ Submonoid.closure (word θ '' (P.support : Set (I →₀ ℕ)))) :
    compatible θ P χ := by
  have ht : Submonoid.closure (word θ '' (P.support : Set (I →₀ ℕ))) ≤
      compatibleSet θ P := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨m,hm,rfl⟩
    exact fun g h e => same θ g h P e m hm
  exact ht hh

def repr (Q : MvPolynomial I K) : G :=
  if h : ∃ g, act θ g P = Q then Classical.choose h else 1

def weight (Q : MvPolynomial I K) : MvPolynomial I K := C ((χ (repr θ P Q))⁻¹)

theorem phase (g : G) : χ g ≠ 0 := by
  intro h
  have hh := map_mul χ g g⁻¹
  rw [mul_inv_cancel,map_one,h,zero_mul] at hh
  exact one_ne_zero hh

theorem value (h : compatible θ P χ) (g : G) :
    weight θ P χ (act θ g P) = C ((χ g)⁻¹) := by
  have he : ∃ g', act θ g' P = act θ g P := ⟨g,rfl⟩
  rw [weight,repr,dite_eq_left he,h _ _ (Classical.choose_spec he)]

theorem nonvanish (x : MvPolynomial I K) : weight θ P χ x ≠ 0 :=
  C_ne_zero.mpr (inv_ne_zero (phase χ _))

variable [Fintype G]

def orbit : Finset (MvPolynomial I K) := Finset.univ.image fun g => act θ g P

theorem hit (g : G) : act θ g P ∈ orbit θ P := Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩

theorem inside (g : G) {Q : MvPolynomial I K} (hq : Q ∈ orbit θ P) :
    act θ g Q ∈ orbit θ P := by
  obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hq
  simp only [compose]
  exact hit θ P _

theorem source : P ∈ orbit θ P := by simpa [one] using hit θ P 1

theorem noZero (hp : P ≠ 0) : (0 : MvPolynomial I K) ∉ orbit θ P := by
  intro h
  obtain ⟨g,_,e⟩ := Finset.mem_image.mp h
  exact nonzero θ g hp e

theorem adjust (h : compatible θ P χ) (g : G)
    {Q : MvPolynomial I K} (hq : Q ∈ orbit θ P) :
    act θ g (weight θ P χ Q) = C (χ g) * weight θ P χ (act θ g Q) := by
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq
  rw [compose,value θ P χ h,value θ P χ h,actC,← map_mul,map_mul χ, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (phase χ g),one_mul]

end
end PhaseClass
