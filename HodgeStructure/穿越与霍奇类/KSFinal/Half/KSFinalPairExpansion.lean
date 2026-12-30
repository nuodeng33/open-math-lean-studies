import KSFinalPairProduct

namespace KSFinal
noncomputable section
open Forms KSFull
namespace Actual

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



theorem sample_orthogonal : ∀ i : Fin 3,
    (1:Fin 8) ≠ negFirst i ∧ (1:Fin 8) ≠ negLast i ∧
    (2:Fin 8) ≠ negFirst i ∧ (2:Fin 8) ≠ negLast i ∧ negFirst i ≠ negLast i := by
  decide +kernel

theorem sample_weights (d : ℚ) (i : Fin 3) :
    nuV d 1=1 ∧ nuV d 2=1 ∧ nuV d (negFirst i) = -weight3 d i ∧
    nuV d (negLast i) = -1 := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem sample_pair (d : ℚ) (z : QMat) (h : fourPass d z) (i : Fin 3) :
    eV d (negFirst i)*eV d 2*z=z*(eV d (negFirst i)*eV d 2) ∧
    eV d 1*eV d (negLast i)*z=z*(eV d 1*eV d (negLast i)) := by
  let h0 := hyperbola (weight3 d i)
  let c := partner h0.1
  let R := Subalgebra.centralizer ℚ ({z} : Set QMat)
  have hr (X) : X∈R ↔ X*z=z*X := by
    rw [Subalgebra.mem_centralizer_iff,Set.forall_mem_singleton,eq_comm]
  rw [← hr,← hr]
  obtain ⟨ha,hb,hc,he⟩ := sample_weights d i
  obtain ⟨h1,h2,h3,h4,h5⟩ := sample_orthogonal i
  obtain ⟨hu,hv⟩ := hyperbola_eq (weight3 d i)
  obtain ⟨hx,hy,hneq⟩ := partner_eq h0.1
  apply TwoPairs.two_frames R _ _ _ _ h0.1 h0.2 c.1 c.2 (weight3 d i)
    _ _ _ _ (eV_anti d 1 2 (by decide)) (eV_anti d _ _ h1) (eV_anti d _ _ h2)
    (eV_anti d _ _ h3) (eV_anti d _ _ h4) (eV_anti d _ _ h5)
    hv hy hu hx hneq ((hr _).mpr (says_first d z h)) ((hr _).mpr (says_others d z h i))
  · rw [eV_square,ha,one_smul]
  · rw [eV_square,hb,one_smul]
  · rw [eV_square,hc]
  · rw [eV_square,he,neg_smul,one_smul]

theorem test_index : ∀ i : Fin 8, i=1 ∨ i=2 ∨
    (∃ j, i=negFirst j) ∨ (∃ j, i=negLast j) := by decide +kernel

theorem four_implies {d : ℚ} (hd : d ≠ 0) (z : QMat) (h : fourPass d z) :
    (system hd).shared 0 z.transpose := by
  let F := system hd
  let v := fun i : Fin 8 => F.τ i.succ z.transpose
  have hm (i j : Fin 8) (hc : eV d i * eV d j * z = z * (eV d i * eV d j)) : v j = v i := by
    apply (F.product_criterion _ _ _).mp
    have hw := congrArg Matrix.transpose hc
    simp only [Matrix.transpose_mul] at hw
    exact hw.symm
  have h2 := hm _ _ (says_first d z h)
  have hi (i : Fin 8) : v 2 = v i := by
    rcases test_index i with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · exact h2
    · rfl
    · exact hm _ _ (sample_pair d z h j).1
    · exact h2.trans (hm _ _ (sample_pair d z h j).2).symm
  have ha (i : Axis) : i ≠ 0 → v 2 = F.τ i z.transpose :=
    Fin.cases (fun h => (h rfl).elim) (fun x _ => hi x) i
  exact fun i h1 j h2 => (ha i h1).symm.trans (ha j h2)

theorem four_iff (L : Type*) [Field L] [CharZero L] {d : ℚ} (hd : d ≠ 0) (z : QMat) :
    fourPass d z ↔ universal L d z := by
  rw [(seven_test L hd z).1,(seven_test L hd z).2.1,form_iff_shared hd]
  refine ⟨four_implies hd z,?_⟩
  intro h i
  exact form_intertwines ℚ hd z ((form_iff_shared hd z).mpr h) _ _

end Actual

end
end KSFinal
