import SheetsDescent

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (L : Submodule ℤ (ι → ℤ)) (D : ℕ)

def exactly : Submodule ℤ (Tab ι) :=
  Submodule.span ℤ {C | ∃ (t : ℕ) (v : ι → ℤ),
    t ∣ D ∧ (t : ℤ) • v ∈ L ∧ C = (t : ℤ) • square v}

def payable : Submodule ℤ (Tab ι) :=
  Submodule.span ℤ {C | ∃ (t : ℕ) (v : ι → ℤ),
    0 < t ∧ t ≤ D ∧ (t : ℤ) • v ∈ L ∧ C = (t : ℤ) • square v}

def plane : Submodule ℤ (Tab ι) where
  carrier := {C | Cᵀ = C ∧ ∀ i, C.col i ∈ L}
  zero_mem' := ⟨transpose_zero, fun _ => L.zero_mem⟩
  add_mem' := by
    rintro A B ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨by rw [transpose_add,ha,hb],fun i => L.add_mem (ha' i) (hb' i)⟩
  smul_mem' := by
    rintro a A ⟨ha,ha'⟩
    exact ⟨by rw [transpose_smul,ha],fun i => L.smul_mem a (ha' i)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem on_plane (a : ℤ) (v : ι → ℤ) (h : a • v ∈ L) :
    a • square v ∈ plane L := by
  constructor
  · ext i j
    simp [square,vecMulVec_apply,mul_comm]
  · intro i
    have e : (a • square v).col i = v i • (a • v) := by
      ext j
      simp only [Matrix.col_apply,square,Matrix.smul_apply,vecMulVec_apply,
        Pi.smul_apply,smul_eq_mul]
      ring
    rw [e]
    exact L.smul_mem _ h

omit [Fintype ι] [DecidableEq ι] in
theorem inside : exactly L D ≤ plane L := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t,v,_,h,rfl⟩
  exact on_plane L _ _ h

omit [Fintype ι] [DecidableEq ι] in
theorem receives (t : ℕ) (ht : t ∣ D) : accepts L (exactly L D) (t : ℤ) :=
  fun v h => Submodule.subset_span ⟨t,v,ht,h,rfl⟩

theorem fill (hd : 0 < D) (h : ∀ v : ι → ℤ, (D : ℤ) • v ∈ L) :
    exactly L D = plane L := by
  refine le_antisymm (inside L D) ?_
  rintro C ⟨hs,hc⟩
  exact generate hd h (receives L D) C hs hc

omit [Fintype ι] [DecidableEq ι] in
theorem low (v : ι → ℤ) (hv : v ∈ L) : square v ∈ exactly L 1 := by
  simpa using receives L 1 1 (dvd_refl _) v (by simpa using hv)

end
end IntegralSheets
