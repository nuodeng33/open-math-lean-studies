import Mathlib.Algebra.Module.BigOperators
import FermatTateOrient
import FermatTateBox
import FermatTateCaps

namespace FermatTate
noncomputable section

theorem norm_at_box {M : Type} [AddCommGroup M] [IsAddTorsionFree M]
    (σ : M →+ M) (f : Fin 2 → M) (z : M)
    (c : Fin 6 → Box) (s u v : Fin 6 → ℤ)
    (hs : ∀ k, Sign (s k)) (hu : ∀ k, Sign (u k)) (hv : ∀ k, Sign (v k))
    (hr : Rectangles c s u v) (hi : ∀ j j', 6 ∣ column c s v j - column c s v j')
    (h7 : 7 ∣ ∑ k, ((c k).1.val+1 : ℤ) * u k)
    (h5 : 5 ∣ ∑ k, ((c k).2.val+1 : ℤ) * v k)
    (e : (6:ℕ) • z = ∑ j, column c s v j • (f j - σ (f j))) :
    ∃ w, z = w - σ w := by
  choose t ht using four_twenty c s u v hs hu hv hr hi h7 h5
  refine ⟨∑ j, t j • f j,
    IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (n:=6) (by decide)
      (add_comm _ _) ?_⟩
  rw [e,map_sum,←Finset.sum_sub_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ht j,mul_smul,map_zsmul,zsmul_sub]
  exact natCast_zsmul _ _


def BoxObstruction : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : IsAddTorsionFree M)
    (σ : M →+ M) (f : Fin 2 → M) (z : M)
    (c : Fin 6 → Box) (s u v : Fin 6 → ℤ),
    (∀ k, Sign (s k)) ∧ (∀ k, Sign (u k)) ∧ (∀ k, Sign (v k)) ∧
    Rectangles c s u v ∧ (∀ j j', 6 ∣ column c s v j - column c s v j') ∧
    (7 ∣ ∑ k, ((c k).1.val+1 : ℤ) * u k) ∧
    (5 ∣ ∑ k, ((c k).2.val+1 : ℤ) * v k) ∧
    (6:ℕ) • z = (∑ j, column c s v j • (f j - σ (f j))) ∧
    ¬ ∃ w, z = w - σ w

theorem exclude_seven {m : Fin 6 → ℚ}
    (ceiling : ∀ i, m i ≤ 1/3)
    (low : Paired 4 (Weight m) 1 ∨ (∃ b, 2*b ≤ Weight m ∧ Detect b))
    (sat : (∀ i, m i = 1/3) → Oriented ∨ BoxObstruction) : False := by
  have h2 : 2 ≤ Weight m := by
    rcases low with h | ⟨b,hb,hd⟩
    · exact paired_two h le_rfl
    · linarith [hd.unit]
  rcases sat (cap_attained ceiling (by linarith)) with h |
      ⟨M,instM,instT,σ,f,z,c,s,u,v,hs,hu,hv,hr,hi,h7,h5,e,hn⟩
  · exact no_oriented h
  · exact hn (norm_at_box σ f z c s u v hs hu hv hr hi h7 h5 e)

end
end FermatTate
