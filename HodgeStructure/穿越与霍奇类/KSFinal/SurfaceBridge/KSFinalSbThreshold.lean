import KSFinalSbCapacity

namespace KSFinal
noncomputable section
namespace SurfaceBridge
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {A : Type} [AddCommMonoid A] {C : A→ℕ→Prop} {N : ℕ} {X : Fin (N+1)→A}

variable {ε : ℝ} {I : Finset (Fin (N+1))}

theorem quote_mix (p : Fin (N+1)→Quotes C) (I : Finset (Fin (N+1))) (hi : I.Nonempty)
    (x : A) : quote (mix p I hi) x=(∑ j∈I, quote (p j) x)/I.card := rfl

theorem mix_hit (p : Fin (N+1)→Quotes C) (hp : ∀ j i, quote (p j) (X i)=if i=j then 0 else 1)
    (hi : I.Nonempty) {i : Fin (N+1)} (hx : i∈I) :
    quote (mix p I hi) (rest X i)=((I.card:ℝ)*N-((I.card:ℝ)-1))/I.card := by
  rw [quote_mix]
  have hr (j) : quote (p j) (rest X i)=((N:ℝ)-1)+(if i=j then 1 else 0 : ℝ) := by
    rw [basis_read (hp j)]
    split <;> ring
  simp only [hr,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.sum_ite_eq,ite_eq_left hx]
  ring

theorem Data.fit (d : Data C X) (h : (I.card:ℝ)*(1-ε)≤1) :
    ∃ p : Quotes C, ∀ i∈I, OK C X ε p i := by
  by_cases hi : I.Nonempty
  · choose p hp using d.localQuote
    refine ⟨mix p I hi,?_⟩
    intro i hx
    rw [d.ok_iff,mix_hit p hp hi hx,← sub_le_iff_le_add]
    apply (le_div_iff₀ (show (0:ℝ)<I.card by exact_mod_cast Finset.card_pos.mpr hi)).mpr
    linarith
  exact ⟨zeroQuote C,fun i h' => (hi ⟨i,h'⟩).elim⟩

theorem Data.sharing (d : Data C X) (I : Finset (Fin (N+1))) (ε : ℝ) :
    (∃ p : Quotes C, ∀ i∈I, OK C X ε p i) ↔ (I.card:ℝ)*(1-ε)≤1 :=
  ⟨fun ⟨_,h⟩ => d.capacity h,d.fit⟩

theorem Data.half (d : Data C X) (i j : Fin (N+1)) (h : i≠j) (ε : ℝ) :
    (∃ p : Quotes C, OK C X ε p i ∧ OK C X ε p j) ↔ 1/2≤ε := by
  have he := d.sharing {i,j} ε
  have hc : ({i,j}:Finset (Fin (N+1))).card=2 := by simp [h]
  rw [hc,Nat.cast_ofNat] at he
  simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at he
  rw [he]
  constructor <;> intro h' <;> linarith

end SurfaceBridge
end
end KSFinal
