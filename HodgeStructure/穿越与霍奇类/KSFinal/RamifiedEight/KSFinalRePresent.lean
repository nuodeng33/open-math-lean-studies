import KSFinalRePareto

namespace KSFinal
noncomputable section
namespace RamifiedEight
open SpectralMenu StructureCompetition SupportChoice RamifiedJet
open scoped Classical

variable {K : Type} [Field K] {E H c j e i : ℕ}

def Robust (K : Type) [Field K] (j c : ℕ) : Prop :=
  0 < j ∧ ∃ (A : Type) (_ : TopologicalSpace A)
    (p : A → Pts (axes (ok K 8 64 c))), Continuous p ∧ Function.Surjective p ∧
      Nonempty (ConnectedComponents (robustLocus (out (axes (ok K 8 64 c)) ∘ p))) ∧
      W_R (out (axes (ok K 8 64 c)) ∘ p) (marks 8) j = 0

def Stable (K : Type) [Field K] (j c : ℕ) : Prop :=
  0 < j ∧ ∃ (A : Type) (_ : TopologicalSpace A)
    (p : A → Pts (axes (ok K 8 64 c))), Continuous p ∧ Function.Surjective p ∧
      Nonempty (ConnectedComponents (stableCore (out (axes (ok K 8 64 c)) ∘ p))) ∧
      W_M (out (axes (ok K 8 64 c)) ∘ p) (marks 8) j = 0

theorem robust_iff (K : Type) [Field K] : Robust K j c ↔ Good K j c := by
  constructor
  · rintro ⟨hj,A,top,p,hc,hp,hn,hz⟩
    apply (good_iff K hj).2
    have hi := intrinsic_table K (by decide : 0 < 64) hj c
    have h := (hi.2.2.2 A p hc hp).1 hn
    by_contra hh
    rw [hz,ite_eq_right hh] at h
    exact not_le_of_gt zero_lt_one h
  · intro h
    have hi := intrinsic_table K (by decide : 0 < 64) h.1 c
    rw [ite_eq_left ((good_iff K h.1).1 h)] at hi
    exact ⟨h.1,_,inferInstance,id,continuous_id,Function.surjective_id,
      (axes_components (ok K 8 64 c)).1,hi.2.1⟩

theorem stable_iff (K : Type) [Field K] : Stable K j c ↔ Good K j c := by
  constructor
  · rintro ⟨hj,A,top,p,hc,hp,hn,hz⟩
    apply (good_iff K hj).2
    have hi := intrinsic_table K (by decide : 0 < 64) hj c
    have h := (hi.2.2.2 A p hc hp).2 hn
    by_contra hh
    rw [hz,ite_eq_right hh] at h
    exact not_le_of_gt zero_lt_one h
  · intro h
    have hi := intrinsic_table K (by decide : 0 < 64) h.1 c
    rw [ite_eq_left ((good_iff K h.1).1 h)] at hi
    exact ⟨h.1,_,inferInstance,id,continuous_id,Function.surjective_id,
      (axes_components (ok K 8 64 c)).2,hi.2.2.1⟩

end RamifiedEight
end
end KSFinal
