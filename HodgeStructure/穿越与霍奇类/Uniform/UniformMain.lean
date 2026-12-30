import UniformPrice

namespace StableFill
open Finset
noncomputable section
variable {I G : Type*} [Fintype I] [AddCommGroup G]

open Filter
variable {J : Type*} [Fintype J]

def Domain (u v : I → G) (d : G →+ G) (r : ℕ) (o : G) (z : ℕ → G)
    (rank : G →+ ℤ) :=
  (∀ a, d (d a) = a) ∧ d o=o ∧ (∀ R, d (z R)=z R) ∧
  (∀ a, rank (d a)=rank a) ∧ (∀ i, rank (u i)=r) ∧ (∀ i, rank (v i)=r) ∧
  rank o=1 ∧ ∀ R, rank (z R)=0

theorem expanse (r : ℕ) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hs : ∀ᶠ R in atTop, slots I r (m R) ≤ R)
    (N : ℕ) : ∃ M, ∀ R ≥ M, slots I r (m R) ≤ R ∧ N ≤ m R :=
  eventually_atTop.mp (hs.and (tendsto_atTop.mp hm N))

theorem full (u v : I → G) (d : G →+ G) (r : ℕ) (o : G) (z : ℕ → G)
    (rank : G →+ ℤ) (hd : Domain u v d r o z rank)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hs : ∀ᶠ R in atTop, slots I r (m R) ≤ R)
    (x y : J → G) (b : J → I → ℤ)
    (hy : ∀ j, y j = x j + r • o + residue u v (b j)) :
    ∃ M, ∀ R ≥ M,
    fixedShape u v d o r (m R) R (z R) rank ∧ joint u v d o r (m R) R (z R) x y b := by
  obtain ⟨hi,ho,hz,hr,hu,hv,he,h0⟩ := hd
  obtain ⟨M,hM⟩ := expanse r m hm hs (classBound b)
  refine ⟨M,fun R hR => ?_⟩
  exact batch u v d o r (m R) R (z R) x y b rank hi ho (hz R) hr hu hv he (h0 R)
    (hM R hR).1 (hM R hR).2 hy

end
end StableFill
