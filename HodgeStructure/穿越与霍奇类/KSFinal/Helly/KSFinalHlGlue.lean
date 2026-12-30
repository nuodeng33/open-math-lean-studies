import KSFinalHlChoose

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

variable {R : ι→Ask a} {I : Finset ι}

theorem partial_solution (hl : Local R I) (n : ℕ) : ∃ t, Prefix R I t n := by
  induction n with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    choose u hu using can_pick hl ht
    let v : Value a := fun k => if k.1.val=n then u k else t k
    refine ⟨v,?_⟩
    intro k hk
    have he : Allow R I k (v k) ∧ ∀ i, Up i k → Match R I i k (t i) (v k) := by
      by_cases h : k.1.val=n
      · simpa only [v,ite_eq_left h] using hu k h
      simpa only [v,ite_eq_right h] using ht k (by omega)
    refine ⟨he.1,?_⟩
    intro i hi
    have hx := hi.strict
    have hv : v i=t i := ite_eq_right (by omega)
    rw [hv]
    exact he.2 i hi

/-- Every finite family of requests determined by tight single and
    adjacent measurements is compatible exactly when its subfamilies
    of cardinality at most max(2,a) are compatible. -/
theorem glue (hr : ∀ i∈I, Locked (R i)) (hl : Local R I) : Shared R I := by
  obtain ⟨t,ht⟩ := partial_solution hl a
  have ho (k : Key a) := ht k k.1.isLt
  have he : Test t :=
    ⟨fun k => (ho k).1.1,fun i k h => ((ho k).2 i h).1⟩
  refine ⟨t,he,?_⟩
  intro i hi
  apply hr i hi t he
  · intro k b h
    exact (ho k).1.2.1 b (pin_one (force_one hi h))
  intro j k b hup h
  exact ((ho k).2 j hup).2 b (force_one hi h)

theorem shared_iff (hr : ∀ i∈I, Locked (R i)) : Shared R I ↔ Local R I := by
  refine ⟨?_,glue hr⟩
  rintro ⟨t,ht⟩ J hj _
  exact ⟨t,ht.restrict hj⟩

end Helly
end
end KSFinal
