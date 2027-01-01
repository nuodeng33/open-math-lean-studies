import MoSet

namespace SignalPair
open Finset
variable {I : Type} [Fintype I] {M : I → I → ℤ} {t h r : ℤ} {x y : I → ℤ}
variable {H : Type} [Fintype H]

def folded (σ : I → Equiv.Perm I) (μ : I × H → ℤ) (i j : I) :=
  ∑ l, μ (σ i j,l)

theorem extend {a : I} {b : H} {σ : I → Equiv.Perm I}
    (hσ : ∀ i, σ i i = a) {μ : I × H → ℤ} (f : Sgn μ) (e : μ (a,b) = 1)
    (s : ∑ j, μ j = 1-t) :
    Table (folded σ μ) (Fintype.card H) t := by
  have z (i j : I) : Sgn (fun l => μ (σ i j,l)) := fun l => f _
  refine ⟨fun i j => bits (z i j),?_,?_⟩
  · intro i
    exact plus (z i i) (a := b) (by rw [hσ]; exact e)
  · intro i
    rw [← s,Fintype.sum_prod_type]
    exact Equiv.sum_comp (σ i) (fun j => ∑ l, μ (j,l))

theorem available (a : I) (b : H) (σ : I → Equiv.Perm I)
    (hσ : ∀ i, σ i i = a) (w : window ((Fintype.card H : ℤ)*Fintype.card I) t r) :
    ∃ μ : I × H → ℤ, Sgn μ ∧ μ (a,b) = 1 ∧
      Table (folded σ μ) (Fintype.card H) t := by
  have w' : window (Fintype.card (I × H)) t r := by
    simpa [Fintype.card_prod,mul_comm] using w
  obtain ⟨μ,u,v,p⟩ := select (a,b) w'
  exact ⟨μ,u,v,extend hσ u v p⟩

end SignalPair
