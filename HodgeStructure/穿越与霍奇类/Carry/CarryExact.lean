import CarryRetract
namespace Sections
open LinearMap Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def Fits (a : Submodule K V) (b : Submodule K (Dual K V)) (q : ℕ) :=
    ∃ f : Fin q → V, ∃ g : Fin q → Dual K V,
    (∀ i, f i ∈ a) ∧ (∀ j, g j ∈ b) ∧ ∀ i j, g j (f i) = if i=j then 1 else 0

theorem limit {a : Submodule K V} {b : Submodule K (Dual K V)} {q : ℕ}
    (h : Fits a b q) : q ≤ finrank K (pairImage a b) := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  let p := b.dualCoannihilator.mkQ
  let v : Fin q → pairImage a b := fun i => ⟨p (f i),f i,hf i,rfl⟩
  have hi : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    have hq : p (∑ j, w j • f j) = 0 := by
      have hd := congrArg (pairImage a b).subtype hw
      simpa [map_sum,v] using hd
    have hv := (Submodule.Quotient.mk_eq_zero _).mp hq
    have hz := (Submodule.mem_dualCoannihilator _).mp hv (g i) (hg i)
    simpa [map_sum,he] using hz
  simpa using hi.fintype_card_le_finrank

theorem exact_count (a : Submodule K V) (b : Submodule K (Dual K V)) :
    IsGreatest {q | Fits a b q} (finrank K (pairImage a b)) :=
  ⟨realize a b,fun _ h => limit h⟩

end
end Sections
