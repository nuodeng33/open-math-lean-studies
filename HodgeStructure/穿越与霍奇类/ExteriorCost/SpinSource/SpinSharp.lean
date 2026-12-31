import SpinBlock

namespace SpinSource

noncomputable def enumeration (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  Fintype.equivOfCardEq (by simp)

noncomputable def basic (n : ℕ) : Table n (2 ^ n) where
  wt e i := if enumeration n e i then -1 else 1
  root e i j := by
    cases enumeration n e i <;> cases enumeration n e j <;>
      first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨-1,by decide⟩
  signs e a := by
    refine ⟨(enumeration n).symm (fun k => xor (enumeration n e k) (a k)), ?_⟩
    funext k
    simp only [Equiv.apply_symm_apply,signed]
    cases a k <;> cases enumeration n e k <;> decide
  reads e i := by
    cases enumeration n e i
    · exact ⟨1,-1,Or.inl rfl,Or.inr rfl,by decide⟩
    · exact ⟨-1,1,Or.inr rfl,Or.inl rfl,by decide⟩

theorem basic_read (a : Fin n → Bool) (i : Fin n) :
    (basic n).wt ((enumeration n).symm a) i = if a i then -1 else 1 := by
  simp [basic]

theorem sharp (a : Fin n → Bool) :
    ∃ e f, ∀ i, (basic n).wt e i + (basic n).wt f i =
                    if a i then 2 else 0 := by
  refine ⟨(enumeration n).symm (fun _ => false),
    (enumeration n).symm (fun i => !(a i)),?_⟩
  intro i
  rw [basic_read,basic_read]
  cases a i <;> decide

end SpinSource
