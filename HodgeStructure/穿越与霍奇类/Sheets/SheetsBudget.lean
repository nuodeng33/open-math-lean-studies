import SheetsCoprime

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {L : Submodule ℤ (ι → ℤ)} {k d : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem covers (L : Submodule ℤ (ι → ℤ)) (k : ℕ) :
    payable L k ≤ exactly L (pulse k) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t,v,ht,hk,hv,rfl⟩
  exact receives L _ t (single_divides ht hk) _ hv

omit [DecidableEq ι] in
theorem shared (L : Submodule ℤ (ι → ℤ)) (hk : 0 < k) :
    payable L k = exactly L (pulse k) :=
  le_antisymm (covers L k) (separate hk _ (Nat.pos_of_ne_zero (live k))
    (primary.mp (dvd_refl _)))

omit [DecidableEq ι] in
theorem budget (L : Submodule ℤ (ι → ℤ)) (hk : 0 < k) (A : Tab ι) :
    A ∈ payable L k ↔ A ∈ plane L ∧
    ∀ p e : ℕ, p.Prime → 0 < e → p^e ∣ obstruction L A → p^e ≤ k := by
  rw [shared L hk,membership (Nat.pos_of_ne_zero (live k)),primary]
  rfl

theorem all_classes {N : ℕ} (hn : 0 < N) (bounds : ∀ v : ι → ℤ, (N : ℤ) • v ∈ L)
    (A : Tab ι) (h : A ∈ plane L) :
    obstruction L A ∣ N ∧ 0 < obstruction L A ∧
      (∀ k : ℕ, 0 < k → (A ∈ payable L k ↔ limited k (obstruction L A))) := by
  have hd := ((membership hn A).mp (show A ∈ exactly L N from (fill L N hn bounds).symm ▸ h)).2
  exact ⟨hd, Nat.pos_of_dvd_of_pos hd hn, fun _ hk => (budget L hk A).trans
    ⟨And.right,fun h' => ⟨h,h'⟩⟩⟩


end
end IntegralSheets
