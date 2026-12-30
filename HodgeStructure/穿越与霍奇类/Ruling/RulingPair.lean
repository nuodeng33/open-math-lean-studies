import RulingTable

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {L Y : Type*} [Fintype L] [DecidableEq L]
  (e : (L × Bool) ≃ Y) (h : L → L) (τ : L → Equiv.Perm Bool)

def pairWord : L × Bool → Y := fun p => e (h p.1,τ p.1 p.2)

theorem pair_eq (hh : Function.Bijective h) :
    delta e (pairWord e h τ) = ↑(∏ a, Equiv.Perm.sign (τ a)) := by
  let ρ := Equiv.ofBijective h hh
  let σ : Equiv.Perm (L × Bool) :=
    Equiv.prodCongrLeft (fun _ : Bool => ρ) * Equiv.prodCongrRight τ
  have he : pairWord e h τ = e ∘ σ := rfl
  rw [he,delta_basis]
  unfold σ
  rw [Equiv.Perm.sign_mul,Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight,Finset.prod_const,card_univ,Fintype.card_bool,
    sq,Int.units_mul_self,one_mul]

theorem pair_zero (hh : ¬ Function.Bijective h) : delta e (pairWord e h τ) = 0 := by
  by_contra hn
  obtain ⟨σ,hs⟩ := delta_perm e hn
  have inj : Function.Injective (pairWord e h τ) := by
    rw [hs]
    exact e.injective.comp σ.injective
  apply hh
  refine (Fintype.bijective_iff_injective_and_card h).mpr ⟨?_,rfl⟩
  intro x y he
  have hm : pairWord e h τ (x,(τ x).symm false) = pairWord e h τ (y,(τ y).symm false) := by
    simp [pairWord,he]
  exact congrArg Prod.fst (inj hm)

theorem pair_sum :
    (↑(∏ a, Equiv.Perm.sign (τ a)) : ℤ) * delta e (pairWord e h τ) =
      if Function.Bijective h then 1 else 0 := by
  classical
  split
  · next hb =>
    rw [pair_eq e h τ hb,← Units.val_mul, Int.units_mul_self]
    rfl
  · next hb => rw [pair_zero e h τ hb,mul_zero]

end
end RulingTrace
