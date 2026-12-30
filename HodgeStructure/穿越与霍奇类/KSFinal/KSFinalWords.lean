import KSFinalObserve
import Mathlib.LinearAlgebra.QuadraticForm.Basis

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


variable {j : ℕ}

theorem contract_zero (d : Module.Dual K M) (v : Fin j → M)
    (h : ∀ i, d (v i) = 0) :
    contractLeft d (ExteriorAlgebra.ιMulti K j v) = 0 := by
  induction j with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply]
    exact contractLeft_one (Q := 0) d
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    change contractLeft d (ι (0 : QuadraticForm K M) (v 0) *
      ExteriorAlgebra.ιMulti K k (Matrix.vecTail v)) = _
    rw [contractLeft_ι_mul, ih (Matrix.vecTail v) (fun i => h i.succ), h, zero_smul,mul_zero,sub_zero]

def word (Q : QuadraticForm K M) (j : ℕ) : (Fin j → M) →ₘₗ[K] CliffordAlgebra Q :=
  (MultilinearMap.mkPiAlgebraFin K j (CliffordAlgebra Q)).compLinearMap fun _ => ι Q

theorem word_val (Q : QuadraticForm K M) (v : Fin j → M) :
    word Q j v = (List.ofFn fun i => ι Q (v i)).prod := by
  rw [word, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]

variable [Invertible (2 : K)]

def altWord (Q : QuadraticForm K M) (j : ℕ) : M [⋀^Fin j]→ₗ[K] CliffordAlgebra Q :=
  ((equivExterior Q).symm.toLinearMap).compAlternatingMap (ExteriorAlgebra.ιMulti K j)

theorem word_exterior (Q : QuadraticForm K M) (v : Fin j → M)
    (h : (QuadraticMap.associated (-Q)).IsOrthoᵢ v) :
    changeForm changeForm.associated_neg_proof (word Q j v) = ExteriorAlgebra.ιMulti K j v := by
  induction j with
  | zero =>
    rw [word_val, List.ofFn_zero, List.prod_nil, changeForm_one, ExteriorAlgebra.ιMulti_zero_apply]
  | succ k ih =>
    have ha : (QuadraticMap.associated (-Q)).IsOrthoᵢ (Matrix.vecTail v) :=
      fun _ _ hne => h ((Fin.succ_injective _).ne hne)
    have hb : word Q (k+1) v = ι Q (v 0) * word Q k (Matrix.vecTail v) := by
      rw [word_val, word_val, List.ofFn_succ,List.prod_cons]
      rfl
    rw [hb,changeForm_ι_mul,ih _ ha,ExteriorAlgebra.ιMulti_succ_apply,
       contract_zero _ (Matrix.vecTail v) (fun i => h (Fin.succ_ne_zero i).symm),sub_zero]

theorem word_orthogonal (Q : QuadraticForm K M) (v : Fin j → M)
    (h : (QuadraticMap.associated (-Q)).IsOrthoᵢ v) :
    word Q j v = altWord Q j v := by
  apply (equivExterior Q).injective
  change equivExterior Q (word Q j v) =
      equivExterior Q ((equivExterior Q).symm (ExteriorAlgebra.ιMulti K j v))
  rw [LinearEquiv.apply_symm_apply]
  exact word_exterior Q v h

theorem alternate_word [FiniteDimensional K M] (Q : QuadraticForm K M) (j : ℕ) :
    MultilinearMap.alternatization (word Q j) =
      j.factorial • altWord Q j := by
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm K (-Q))
  apply b.ext_alternating
  intro w hw
  rw [MultilinearMap.alternatization_apply]
  have hs (σ : Equiv.Perm (Fin j)) :
      Equiv.Perm.sign σ • ((word Q j).domDomCongr σ) (fun i => b (w i)) =
        altWord Q j (fun i => b (w i)) := by
    rw [MultilinearMap.domDomCongr_apply]
    have hh : (QuadraticMap.associated (-Q)).IsOrthoᵢ (fun i => b (w (σ i))) :=
      fun _ _ hne => hb (hw.ne (σ.injective.ne hne))
    rw [word_orthogonal Q _ hh]
    exact ((altWord Q j).map_congr_perm (fun i => b (w i)) σ).symm
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_apply]

end
end KSFinal
