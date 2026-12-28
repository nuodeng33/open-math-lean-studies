import CrossingLocal
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Perturbed.Chamber
noncomputable section
theorem pair_chart_specific (h:Fin 35→Slice3→ℝ) (A:∀ i,AnalyticAt ℝ (h i) 0) (Z:∀ i,h i 0=0)
    (pat:rankPattern (fun i=>gradient (h i))) (a b:Fin 35) (ab:a<b):
    ∃ (C:OpenPartialHomeomorph Slice3 Slice3) (i j k:Fin 3), i≠k ∧ j≠k ∧ i≠j ∧ (∀ ℓ:Fin 3,ℓ=i∨ℓ=j∨ℓ=k) ∧
    (0:Slice3)∈C.source ∧ C 0=0 ∧ AnalyticAt ℝ C 0 ∧ AnalyticAt ℝ C.symm 0 ∧
    (∀ x:Slice3,C x i=h a x) ∧ (∀ x:Slice3,C x j=h b x) := by
  obtain ⟨d,hd⟩:=pair_extends a b ab
  rcases hd with ⟨bd,el⟩|⟨ad,db,el⟩|⟨da,el⟩
  · obtain ⟨C,ce,cs,cz,ia⟩:=regular_chart_6405 h A Z pat a b d ab bd el
    refine ⟨C,0,1,2,by decide,by decide,by decide,by decide,cs,cz,?_,ia,?_,?_⟩
    · rw [ce];exact analyticAt_pi_iff.mpr (fun i=>A (![a,b,d] i))
    · rw [ce];intro x;rfl
    · rw [ce];intro x;rfl
  · obtain ⟨C,ce,cs,cz,ia⟩:=regular_chart_6405 h A Z pat a d b ad db el
    refine ⟨C,0,2,1,by decide,by decide,by decide,by decide,cs,cz,?_,ia,?_,?_⟩
    · rw [ce];exact analyticAt_pi_iff.mpr (fun i=>A (![a,d,b] i))
    · rw [ce];intro x;rfl
    · rw [ce];intro x;rfl
  · obtain ⟨C,ce,cs,cz,ia⟩:=regular_chart_6405 h A Z pat d a b da ab el
    refine ⟨C,1,2,0,by decide,by decide,by decide,by decide,cs,cz,?_,ia,?_,?_⟩
    · rw [ce];exact analyticAt_pi_iff.mpr (fun i=>A (![d,a,b] i))
    · rw [ce];intro x;rfl
    · rw [ce];intro x;rfl
def analyticCross (f g:Slice3→ℝ) (x:Slice3):Prop:=
  ∃ (Q:OpenPartialHomeomorph Slice3 Slice3) (i j k:Fin 3),i≠k ∧ j≠k ∧ i≠j ∧
    x∈Q.source ∧ AnalyticAt ℝ Q x ∧ AnalyticAt ℝ Q.symm (Q x) ∧
    ∀ᶠ w in 𝓝 x, Q w i=f w ∧ Q w j=g w ∧ Q w k=radiusSq w
theorem transverse_all_pairs (h:Fin 35→Slice3→ℝ) (A:∀ i,AnalyticAt ℝ (h i) 0) (Z:∀ i,h i 0=0)
    (pat:rankPattern (fun i=>gradient (h i))) :
    ∀ᶠ x in 𝓝 (0:Slice3), x≠0→∀ a b:Fin 35,a<b→h a x=0→h b x=0→analyticCross (h a) (h b) x := by
  have each (a b:Fin 35):∀ᶠ x in 𝓝 (0:Slice3),x≠0→a<b→h a x=0→h b x=0→analyticCross (h a) (h b) x :=by
    by_cases ab:a<b
    · obtain ⟨C,i,j,k,ik,jk,ij,cov,cs,cz,ca,ia,ci,cj⟩:=pair_chart_specific h A Z pat a b ab
      filter_upwards [crossing_local C cs cz ca ia k] with x tr
      intro nz _ ax bx
      have z (l:Fin 3)(lk:l≠k):C x l=0:=by
        rcases cov l with rfl|rfl|rfl
        · exact (ci x).trans ax
        · exact (cj x).trans bx
        · exact (lk rfl).elim
      obtain ⟨Q,qs,qa,qi,dl⟩:=tr nz z
      refine ⟨Q,i,j,k,ik,jk,ij,qs,qa,qi,?_⟩
      filter_upwards [dl] with w hw
      exact ⟨by simpa only [ik,ite_false,ci] using hw i,by simpa only [jk,ite_false,cj] using hw j,
        by simpa only [ite_true] using hw k⟩
    · exact .of_forall fun _ _ hab=>(ab hab).elim
  have pack:=Filter.eventually_all.mpr (fun a=>Filter.eventually_all.mpr (each a))
  filter_upwards [pack] with x hx
  exact fun nz a b=>hx a b nz
#print axioms transverse_all_pairs
end
end Chapter10.WeakJacobian.Paper.Pert
