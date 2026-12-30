import KSFinalSbClosed

namespace KSFinal
noncomputable section
namespace SurfaceBridge
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {A : Type} [AddCommMonoid A] {C : A→ℕ→Prop} {N : ℕ} {X : Fin (N+1)→A}

variable {ε : ℝ} {I : Finset (Fin (N+1))}

def gap (X : Fin (N+1)→A) (p : Quotes C) := (N:ℝ)-quote p (∑ i,X i)

theorem gap_sum (X : Fin (N+1)→A) (p : Quotes C) :
    ∑ i, (1-quote p (X i)) = 1+gap X p := by
  rw [gap,Finset.sum_sub_distrib,map_sum]
  simp
  ring

theorem Data.required (d : Data C X) {p : Quotes C} {i : Fin (N+1)} (h : OK C X ε p i) :
    1-ε+gap X p ≤ 1-quote p (X i) := by
  rw [gap,← restore X i,map_add]
  linarith [(d.ok_iff ε p i).mp h]

theorem Data.capacity (d : Data C X) {p : Quotes C} (hi : ∀ i∈I, OK C X ε p i) :
    (I.card:ℝ)*(1-ε)≤1 := by
  by_cases h : I.Nonempty
  · have h1 : (1:ℝ)≤I.card := by exact_mod_cast Nat.succ_le_of_lt (Finset.card_pos.mpr h)
    have h2 : 0≤gap X p := sub_nonneg.mpr (allowed p d.save)
    have h3 := mul_nonneg (sub_nonneg.mpr h1) h2
    have he : (I.card:ℝ)*(1-ε+gap X p) ≤ 1+gap X p := by
      calc
        _ = ∑ _i∈I, (1-ε+gap X p) := by simp [mul_add]
        _ ≤ ∑ i∈I, (1-quote p (X i)) := Finset.sum_le_sum fun i hx => d.required (hi i hx)
        _ ≤ ∑ i, (1-quote p (X i)) := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ I) fun i _ _ => d.deficit p i
        _ = _ := gap_sum _ _
    linarith
  simp [Finset.not_nonempty_iff_eq_empty.mp h]

def mix (p : Fin (N+1)→Quotes C) (I : Finset (Fin (N+1))) (hi : I.Nonempty) : Quotes C :=
  ⟨fun x => (∑ i∈I, quote (p i) x) / I.card,
    fun x y => by simp only [map_add,Finset.sum_add_distrib,add_div],
    fun x n h => by
      apply (div_le_iff₀ (by exact_mod_cast Finset.card_pos.mpr hi : (0:ℝ)<I.card)).mpr
      calc
        _ ≤ ∑ _i∈I,(n:ℝ) := Finset.sum_le_sum fun i _ => allowed (p i) h
        _ = _ := by simp [mul_comm]⟩

end SurfaceBridge
end
end KSFinal
