import PhaseClass
import WindowCore

/-! Sliding support visibility, even for a single polynomial
with correlated coefficients. -/
namespace PhaseWindow
open MvPolynomial PhaseAction PhaseClass
open scoped Classical
noncomputable section

variable {K I G : Type*} [Field K] [Group G] [Fintype G]
  (θ : I → G →* K) (P : MvPolynomial I K) (χ : G →* K)

def projected (q : ℕ) : MvPolynomial I K :=
  ∑ Q ∈ orbit θ P, weight θ P χ Q * Q^q

theorem eigen (h : compatible θ P χ) (q : ℕ) (g : G) :
    act θ g (projected θ P χ q) = C (χ g) * projected θ P χ q := by
  unfold projected
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_bij (fun Q _ => act θ g Q)
  · exact fun _ hq => inside θ P g hq
  · exact fun _ _ _ _ e => inj θ g e
  · intro Q hq
    exact ⟨act θ g⁻¹ Q,inside θ P _ hq,by rw [compose,mul_inv_cancel,one]⟩
  · intro Q hq
    rw [map_mul,adjust θ P χ h g hq,map_pow,mul_assoc]

theorem freqOf (h : compatible θ P χ) {q : ℕ} {m : I →₀ ℕ}
    (hm : m ∈ (projected θ P χ q).support) : word θ m = χ := by
  ext g
  apply mul_left_cancel₀ (mem_support_iff.mp hm)
  change (projected θ P χ q).coeff m * frequency θ m g = _
  rw [← onCoeff,eigen θ P χ h,coeff_C_mul,mul_comm]

theorem support (q : ℕ) :
    (projected θ P χ q).support ⊆ (P^q).support := by
  intro m hm
  apply mem_support_iff.mpr
  intro hz
  apply mem_support_iff.mp hm
  rw [projected,coeff_sum]
  apply Finset.sum_eq_zero
  intro Q hq
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq
  rw [weight,coeff_C_mul,← map_pow,onCoeff,hz,zero_mul,mul_zero]

theorem someCoeff {Q : MvPolynomial I K} (hq : Q ≠ 0) : Q.support.Nonempty := by
  by_contra! h
  apply hq
  apply MvPolynomial.ext
  intro m
  by_contra! hne
  have hm : m ∈ Q.support := mem_support_iff.mpr (by simpa using hne)
  simp [h] at hm

theorem hitCharacter (hp : P ≠ 0) (h : compatible θ P χ) (b : ℕ) :
    ∃ j < (orbit θ P).card, ∃ m ∈ (P^(b+j)).support, word θ m = χ := by
  obtain ⟨j,hj,hn⟩ := OrderWindow.visible (orbit θ P) (noZero θ P hp)
    (weight θ P χ) b ⟨P,source θ P,nonvanish θ P χ P⟩
  obtain ⟨m,hm⟩ := someCoeff (Q:=projected θ P χ (b+j)) hn
  exact ⟨j,hj,m,support θ P χ _ hm,freqOf θ P χ h hm⟩

theorem fromSupport (hp : P ≠ 0)
    (hh : χ ∈ Submonoid.closure (word θ '' (P.support : Set (I →₀ ℕ)))) (b : ℕ) :
    ∃ j < (orbit θ P).card, ∃ m ∈ (P^(b+j)).support, word θ m = χ :=
  hitCharacter θ P χ hp (generated θ P χ hh) b

end
end PhaseWindow
