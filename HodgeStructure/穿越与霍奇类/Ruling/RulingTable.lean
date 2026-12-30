import RulingKernel

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {X Y : Type*} [Fintype X] [DecidableEq X] (e : X ≃ Y)

def delta (w : X → Y) : ℤ := by
  classical
  exact ∑ σ : Equiv.Perm X, if w = e ∘ σ then (Equiv.Perm.sign σ : ℤ) else 0

def alternate (g : (X → Y) → ℤ) (w : X → Y) : ℤ :=
  ∑ σ : Equiv.Perm X, (Equiv.Perm.sign σ : ℤ) * g (w ∘ σ)

theorem delta_basis (σ : Equiv.Perm X) : delta e (e ∘ σ) = Equiv.Perm.sign σ := by
  classical
  unfold delta
  rw [sum_eq_single σ]
  · simp
  · intro τ _ ht
    have hh : (e ∘ σ : X → Y) ≠ e ∘ τ := by
      intro he
      exact ht (Equiv.ext fun x => e.injective (congrFun he.symm x))
    exact ite_eq_right hh
  · simp

theorem delta_perm {w : X → Y} (h : delta e w ≠ 0) : ∃ σ : Equiv.Perm X, w = e ∘ σ := by
  by_contra! H
  exact h (Finset.sum_eq_zero fun σ _ => ite_eq_right (H σ))

theorem alternate_dot [Fintype Y] (g : (X → Y) → ℤ) :
    alternate g e = ∑ w, delta e w * g w := by
  classical
  unfold delta
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp

theorem alternate_perm (g : (X → Y) → ℤ) (w : X → Y) (τ : Equiv.Perm X) :
    alternate g (w ∘ τ) = (Equiv.Perm.sign τ : ℤ) * alternate g w := by
  unfold alternate
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rw [show Equiv.mulLeft τ σ = τ * σ from rfl, Equiv.Perm.sign_mul,Units.val_mul]
  have he : (Equiv.Perm.sign τ : ℤ) * Equiv.Perm.sign τ = 1 := by
    rw [← Units.val_mul, Int.units_mul_self]
    rfl
  change _ = (Equiv.Perm.sign τ : ℤ) * (_ * g ((w ∘ τ) ∘ σ))
  rw [← mul_assoc,← mul_assoc,he,one_mul]

theorem repeat_zero (g : (X → Y) → ℤ) {w : X → Y} {a b : X} (hn : a ≠ b)
    (he : w a = w b) : alternate g w = 0 := by
  have hs : w ∘ Equiv.swap a b = w := by
    ext x
    by_cases ha : x = a
    · simpa [ha] using he.symm
    by_cases hb : x = b
    · simpa [hb] using he
    simp [Equiv.swap_apply_of_ne_of_ne ha hb]
  have h := alternate_perm g w (Equiv.swap a b)
  rw [hs, Equiv.Perm.sign_swap hn] at h
  simp at h
  omega

theorem extract [Fintype Y] (g : (X → Y) → ℤ) (w : X → Y) :
    alternate g w = delta e w * ∑ y, delta e y * g y := by
  by_cases h : Function.Injective w
  · have hw := (Fintype.bijective_iff_injective_and_card w).mpr ⟨h,Fintype.card_congr e⟩
    let σ := (Equiv.ofBijective w hw).trans e.symm
    have hh : w = e ∘ σ := by ext x; simp [σ]
    rw [hh,delta_basis,alternate_perm,alternate_dot e]
  · unfold Function.Injective at h
    push Not at h
    obtain ⟨a,b,he,hn⟩ := h
    have hz : delta e w = 0 := by
      by_contra hne
      obtain ⟨σ,rfl⟩ := delta_perm e hne
      exact hn (σ.injective (e.injective he))
    rw [repeat_zero g hn he,hz,zero_mul]

end
end RulingTrace
