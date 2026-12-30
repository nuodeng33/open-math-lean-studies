import KSFinalCcProfile

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {S T : Word} {p q : Counts a}

theorem Run.dominates (h : Run a S p q) :
    (positive a S,negative a S)≤(p,q) := by
  obtain ⟨r,hp,hq⟩ := h.plan.data
  rw [hp,hq]
  constructor <;> intro k <;> simp only [Pi.add_apply] <;> omega

theorem optimum {β : Type} [Preorder β]
    (hl : ∀ x∈S, live a x) (he : 2∣S.card) (ht : (2:ℤ)^(a+2)∣total a S)
    (h : allSigns a S) (f : Counts a × Counts a → β) (hf : Monotone f) :
    IsLeast {b | ∃ p q, Run a S p q ∧ f (p,q)=b}
      (f (positive a S,negative a S)) := by
  refine ⟨⟨_,_,canonical hl ((criterion hl he ht).mp h),rfl⟩,?_⟩
  rintro _ ⟨p,q,hp,rfl⟩
  exact hf hp.dominates

def bill (w : Key a→ℚ) (v : Counts a) := ∑ k, w k*(v k:ℚ)

theorem bill_mono {w : Key a→ℚ} (hw : ∀ k, 0≤w k) :
    Monotone (fun u : Counts a × Counts a => bill w (u.1+u.2)) := by
  intro p q hpq
  apply Finset.sum_le_sum
  intro i _
  have h : p.1 i+p.2 i ≤ q.1 i+q.2 i := Nat.add_le_add (hpq.1 i) (hpq.2 i)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (hw i)

theorem weighted (hl : ∀ x∈S, live a x) (he : 2∣S.card)
    (ht : (2:ℤ)^(a+2)∣total a S) (h : allSigns a S)
    {w : Key a→ℚ} (hw : ∀ k, 0≤w k) :
    IsLeast {b | ∃ p q, Run a S p q ∧ bill w (p+q)=b} (bill w (profile a S)) := by
  rw [profile_sum]
  exact optimum hl he ht h _ (bill_mono hw)

end CellCost
end
end KSFinal
