import JunctionCycle

noncomputable section

namespace StarGlue

open Module

variable {d : ℕ}

abbrev Leaves (k : Fin d → ℕ) := (i : Fin d) × Fin (k i + 2)
variable (K : Type*) [Field K] (k : Fin d → ℕ)

def row (z : Leaves k) : (Fin d → K) →ₗ[K] K := LinearMap.proj z.1
def col (z : Leaves k) : Fin d → K :=
  coeff K z.2 • (Pi.single (jump z.1) 1 : Fin d → K)

theorem leaf_return (hd : 2 ≤ d) (z : Leaves k) :
    row K k z (col K k z) = 0 := by
  change coeff K z.2 * ((Pi.single (jump z.1) 1 : Fin d → K) z.1) = 0
  rw [Pi.single_eq_of_ne (fixed_free hd z.1),mul_zero]

theorem centre_return (v : Fin d → K) :
    ∑ z : Leaves k, row K k z v • col K k z = 0 := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_eq_zero
  intro i _
  change ∑ j : Fin (k i + 2), v i • (coeff K j • (Pi.single (jump i) 1 : Fin d → K)) = 0
  rw [←Finset.smul_sum,←Finset.sum_smul,coeff_sum,zero_smul,smul_zero]

theorem return_pair (hd : 2 ≤ d) : Returns (row K k) (col K k) :=
  ⟨leaf_return K k hd,centre_return K k⟩

variable [CharZero K] {W : Submodule K (Fin d → K)} {L : Leaves k → Prop}

theorem forward (h : Subrep (row K k) (col K k) W L) (z : Leaves k) (hl : L z) :
    (Pi.single (jump z.1) 1 : Fin d → K) ∈ W :=
  (W.smul_mem_iff (coeff_ne K z.2)).mp (h.2 z hl)

omit [CharZero K] in
theorem outward (h : Subrep (row K k) (col K k) W L) (z : Leaves k)
    (hw : (Pi.single z.1 1 : Fin d → K) ∈ W) : L z := by
  apply h.1 _ _ hw
  change (Pi.single z.1 1 : Fin d → K) z.1 ≠ 0
  rw [Pi.single_eq_same]
  exact one_ne_zero

theorem fill_basis (h : Subrep (row K k) (col K k) W L) (z : Leaves k) (hl : L z) :
    ∀ j, (Pi.single j 1 : Fin d → K) ∈ W := by
  apply circulate (fun j => (Pi.single j 1 : Fin d → K) ∈ W) (jump z.1)
  · exact forward K k h z hl
  intro i hi
  exact forward K k h ⟨i,0⟩ (outward K k h ⟨i,0⟩ hi)

theorem cyclic_simple : SimpleStar (row K k) (col K k) := by
  intro W L h
  by_cases he : ∃ z, L z
  · obtain ⟨z,hz⟩ := he
    have hall := fill_basis K k h z hz
    right
    refine ⟨Submodule.eq_top_iff'.mpr ?_, fun w => outward K k h w (hall w.1)⟩
    intro v
    rw [← pin_basis K v]
    exact W.sum_mem (fun i _ => W.smul_mem _ (hall i))
  · left
    refine ⟨eq_bot_iff.mpr ?_, fun z hz => he ⟨z,hz⟩⟩
    intro v hv
    rw [Submodule.mem_bot]
    funext i
    by_contra hn
    exact he ⟨⟨i,0⟩, h.1 ⟨i,0⟩ v hv hn⟩

theorem cyclic_feasible (hd : 2 ≤ d) : Feasible K (Fin d) (Leaves k) :=
  ⟨row K k,col K k,return_pair K k hd,cyclic_simple K k⟩

end StarGlue
