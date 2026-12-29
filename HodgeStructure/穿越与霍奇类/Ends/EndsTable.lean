import EndsBlock

open Finset
noncomputable section
namespace EndCosts
open scoped Classical
variable {ι δ : Type} [Fintype δ]

abbrev Table (F : δ → Finset ι) := (b : δ) × Fin (Cost #(F b))

theorem table_size (F : δ → Finset ι) :
    Fintype.card (Table F) = ∑ b, Cost #(F b) := by
  unfold Table
  simp

variable (F : δ → Finset ι) (v : ∀ b, Fin (Cost #(F b)) → Row ι)

def join (t : Table F) : Row ι := v t.1 t.2

theorem join_sum (f : Row ι → ℤ) :
    ∑ t, f (join F v t) = ∑ b, ∑ a, f (v b a) := by
  exact Fintype.sum_sigma (fun t : (b : δ) × Fin (Cost #(F b)) => f (v t.1 t.2))

theorem join_zero (hn : ∀ b i, ∑ a, v b a i = 0) (i : ι) :
    ∑ t, join F v t i = 0 := by
  have ht := join_sum F v (fun x => x i)
  simpa [hn] using ht

def avoids (S : Finset ι) := ∀ b, ¬ F b ⊆ S

theorem no_cancel (hf : ∀ a b, F a ⊆ F b → a = b)
    (hv : ∀ b J, Good (v b) J ↔ ¬ F b ⊆ J) (J : Finset ι) :
    Good (join F v) J ↔ avoids F J := by
  constructor
  · intro hj b hb
    have ht := restrict_good hj hb
    apply (hv b (F b)).mp _ (Subset.refl _)
    intro f he
    let D := fun a => (∑ x, f (v a x)) - ∑ x, f (-v a x)
    have hz : ∑ a, D a = 0 := by
      unfold D
      rw [sum_sub_distrib, ← join_sum F v f, ← join_sum F v (fun x => f (-x))]
      exact sub_eq_zero.mpr (ht f he)
    rw [sum_eq_single b] at hz
    · exact sub_eq_zero.mp hz
    · intro a _ hne
      exact sub_eq_zero.mpr ((hv a (F b)).mpr (fun h => hne (hf _ _ h)) f he)
    · simp
  · intro h f he
    rw [join_sum F v f, join_sum F v (fun x => f (-x))]
    exact sum_congr rfl fun b _ => (hv b J).mpr (h b) f he

/-- One integer order table, valid for all tests, with exact zero column sums. -/
theorem realization (h₂ : ∀ b, 2 ≤ #(F b)) (hf : ∀ a b, F a ⊆ F b → a = b) :
    ∃ w : Table F → Row ι, (∀ i, ∑ t, w t i = 0) ∧
      (∀ J, Good w J ↔ avoids F J) ∧ Fintype.card (Table F) = ∑ b, Cost #(F b) := by
  choose v hv hn using fun b => block (F b) (h₂ b)
  exact ⟨join F v,join_zero F v hn,no_cancel F v hf hv,table_size F⟩

end EndCosts
end