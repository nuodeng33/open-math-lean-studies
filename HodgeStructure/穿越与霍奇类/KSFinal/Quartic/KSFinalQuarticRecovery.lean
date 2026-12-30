import KSFinalQuarticSignals

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


variable (p : Parameters d)

theorem all_moving (R : Subalgebra ℚ QMat)
    (hp : P d ∈ R) (h1 : C1 p∈R) (h2 : C2 p∈R) (h3 : C3 p∈R) (i : Fin 3) :
    moving p i ∈ R := by
  fin_cases i
  · exact diagonal_split R _ _ _ (P_sq d) (moving_odd p 0) (side_even 1 2 _) hp h1
  · exact diagonal_split R _ _ _ (P_sq d) (moving_odd p 1) (side_even 0 2 _) hp h2
  · exact diagonal_split R _ _ _ (P_sq d) (moving_odd p 2) (side_even 0 1 _) hp h3

theorem recover_others (R : Subalgebra ℚ QMat) (i : Fin 3) (h : moving p i∈R) :
    U d i*posB d ∈ R ∧ posA d * V d i ∈ R := by
  obtain ⟨ha,hb,hc,he⟩ := sample_weights d i
  have hx : eV d 1 * eV d 1 = 1 := by rw [eV_square,ha,one_smul]
  have hy : eV d 2 * eV d 2 = 1 := by rw [eV_square,hb,one_smul]
  obtain ⟨hpu,hpv,hqu,hqv,huv⟩ := sample_orthogonal i
  have hX : U d i*posB d*(U d i*posB d) = weight3 d i • (1:QMat) := by
    rw [U,posB,TwoPairs.common_right _ _ _ hy (eV_anti d _ _ hqu),
      eV_square,hc,neg_smul,neg_neg]
  have hY : posA d*V d i*(posA d*V d i)=1 := by
    rw [posA,V,TwoPairs.common_left _ _ _ hx (eV_anti d _ _ hpv),eV_square,he,
      neg_smul,one_smul,neg_neg]
  have hz : p.b*p.c*(p.a*p.e) ≠ 0 := by
    rw [show p.b*p.c*(p.a*p.e)=p.a*p.b*p.c*p.e by ring]
    exact p.abc.ne'
  exact get_pair R _ _ _ _ _ hX hY (TwoPairs.disjoint _ _ _ _
    (eV_anti d _ _ hpu.symm) (eV_anti d _ _ huv)
    (eV_anti d 2 1 (by decide)) (eV_anti d _ _ hqv))
    (p.separated _ (by unfold weight3;split <;> simp)) hz h

theorem shared_of_quartic (hd : 0 < d) (z : QMat) (h : intertwines ℝ d (X p) (Y p) z) :
    (system hd.ne').shared 0 z.transpose := by
  let F := system hd.ne'
  let v := fun i : Fin 8 => F.τ i.succ z.transpose
  let R := Subalgebra.centralizer ℚ ({z} : Set QMat)
  have hr (A) : A∈R ↔ A*z=z*A := by
    rw [Subalgebra.mem_centralizer_iff,Set.forall_mem_singleton,eq_comm]
  have hp : P d∈R := (hr _).mpr (main_axis hd p z h)
  obtain ⟨_,h1,h2,h3⟩ := parts p z h
  have hu (i) := recover_others p R i (all_moving p R hp ((hr _).mpr h1)
    ((hr _).mpr h2) ((hr _).mpr h3) i)
  have hm (i j : Fin 8) (hc : eV d i * eV d j ∈ R) : v j = v i := by
    apply (F.product_criterion _ _ _).mp
    have hw := congrArg Matrix.transpose ((hr _).mp hc)
    simp only [Matrix.transpose_mul] at hw
    exact hw.symm
  have hp' := hm 1 2 hp
  have hi (i : Fin 8) : v 2 = v i := by
    rcases test_index i with rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · exact hp'
    · rfl
    · exact hm _ _ (hu j).1
    · exact hp'.trans (hm _ _ (hu j).2).symm
  have ha (i : Axis) : i ≠ 0 → v 2 = F.τ i z.transpose :=
    Fin.cases (fun h => (h rfl).elim) (fun x _ => hi x) i
  exact fun i h1 j h2 => (ha i h1).symm.trans (ha j h2)

def complete (d : ℚ) (x y : Fin 8 → ℝ) :=
  ∀ z : QMat, intertwines ℝ d x y z ↔ universal ℝ d z

theorem one_period (hd : 0 < d) : complete d (X p) (Y p) := by
  obtain ⟨hx,hy,hm⟩ := frame_norm p
  intro z
  refine ⟨fun h => ?_,fun h => h _ _ hx hy hm⟩
  rw [(seven_test ℝ hd.ne' z).1,(seven_test ℝ hd.ne' z).2.1,form_iff_shared hd.ne']
  exact shared_of_quartic p hd z h

end Quartic
end
end KSFinal
