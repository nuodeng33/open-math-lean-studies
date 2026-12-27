import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Abel
namespace StructureCompetition.Physical45.CompensationRoots
universe u v w z
noncomputable section
variable {L : Type u} {U : Type v} {M : Type w} {V : Type z}
 [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup U] [NormedSpace ℝ U]
 [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Full derivative in lower and upper coordinates. No equation is discarded. -/
def fullBlock (A:L→L[ℝ]M) (B:U→L[ℝ]M) (C:L→L[ℝ]V) (D:U→L[ℝ]V) :
    L×U→L[ℝ]M×V :=
 ((A.comp (ContinuousLinearMap.fst ℝ L U))+(B.comp (ContinuousLinearMap.snd ℝ L U))).prod
 ((C.comp (ContinuousLinearMap.fst ℝ L U))+(D.comp (ContinuousLinearMap.snd ℝ L U)))
def schur (A:L≃L[ℝ]M) (B:U→L[ℝ]M) (C:L→L[ℝ]V) (D:U→L[ℝ]V) :
    U→L[ℝ]V := D-C.comp (A.symm.toContinuousLinearMap.comp B)
theorem fullBlock_apply (A:L→L[ℝ]M) (B:U→L[ℝ]M) (C:L→L[ℝ]V) (D:U→L[ℝ]V) (l:L) (u:U) :
 fullBlock A B C D (l,u)=(A l+B u,C l+D u):=rfl
theorem schur_apply (A:L≃L[ℝ]M) (B:U→L[ℝ]M) (C:L→L[ℝ]V) (D:U→L[ℝ]V) (u:U) :
 schur A B C D u=D u-C (A.symm (B u)):=rfl
theorem schur_lower_lift (A:L≃L[ℝ]M) (B:U→L[ℝ]M) (C:L→L[ℝ]V) (D:U→L[ℝ]V) (u:U) :
 fullBlock A.toContinuousLinearMap B C D (-(A.symm (B u)),u)=(0,schur A B C D u):=by
 rw [fullBlock_apply,schur_apply]
 simp only [ContinuousLinearEquiv.coe_coe,map_neg,A.apply_symm_apply,neg_add_cancel]
 exact Prod.ext rfl (by abel)
/-- Exact joint solve in all coordinates, under the actual lower-equation
isomorphism. The reduced derivative only acts on the upper residual. -/
theorem schur_solve_iff (A:L≃L[ℝ]M) (B:U→L[ℝ]M) (C:L→L[ℝ]V) (D:U→L[ℝ]V)
    (l:L) (u:U) (m:M) (v:V) :
 fullBlock A.toContinuousLinearMap B C D (l,u)=(m,v) ↔
 l=A.symm (m-B u) ∧ schur A B C D u=v-C (A.symm m):=by
 rw [fullBlock_apply,schur_apply]
 constructor
 · intro h
   have h1:=congrArg Prod.fst h
   have h2:=congrArg Prod.snd h
   change A l+B u=m at h1
   change C l+D u=v at h2
   have hl:l=A.symm (m-B u):=by
     apply A.injective
     rw [A.apply_symm_apply]
     exact eq_sub_of_add_eq h1
   refine ⟨hl,?_⟩
   have hC : C l=C (A.symm m)-C (A.symm (B u)) := by rw [hl,map_sub,map_sub]
   calc
     D u-C (A.symm (B u))=C l+D u-C (A.symm m):=by rw [hC]; abel
     _=v-C (A.symm m):=by rw [h2]
 · rintro ⟨hl,hu⟩
   rw [hl,map_sub,map_sub]
   apply Prod.ext
   · simp
   · simp only [map_sub]
     change C (A.symm m)-C (A.symm (B u))+D u=v
     calc
       _=C (A.symm m)+(D u-C (A.symm (B u))):=by abel
       _=v:=by rw [hu];abel
theorem schur_full_bijective (A:L≃L[ℝ]M) (B:U→L[ℝ]M) (C:L→L[ℝ]V) (D:U→L[ℝ]V)
    (h:Function.Bijective (schur A B C D)) :
 Function.Bijective (fullBlock A.toContinuousLinearMap B C D) :=by
 constructor
 · rintro ⟨l,u⟩ ⟨l',u'⟩ hEq
   let y := fullBlock A.toContinuousLinearMap B C D (l',u')
   have h1:fullBlock A.toContinuousLinearMap B C D (l,u)=(y.1,y.2):=hEq.trans (Prod.eta y).symm
   have h2:fullBlock A.toContinuousLinearMap B C D (l',u')=(y.1,y.2):=(Prod.eta y).symm
   obtain ⟨e1,e2⟩:=(schur_solve_iff A B C D l u y.1 y.2).mp h1
   obtain ⟨e3,e4⟩:=(schur_solve_iff A B C D l' u' y.1 y.2).mp h2
   have eu:u=u':=h.1 (e2.trans e4.symm)
   exact Prod.ext (by rw [e1,e3,eu]) eu
 · rintro ⟨m,v⟩
   obtain ⟨u,hu⟩:=h.2 (v-C (A.symm m))
   exact ⟨(A.symm (m-B u),u),(schur_solve_iff A B C D _ _ _ _).mpr ⟨rfl,hu⟩⟩
/-- An arbitrary reduced cokernel row lifts to the true full-row normal. -/
def fullNormal (A:L≃L[ℝ]M) (C:L→L[ℝ]V) (n:V→L[ℝ]ℝ) : M×V→L[ℝ]ℝ :=
 n.comp ((ContinuousLinearMap.snd ℝ M V)-C.comp (A.symm.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ M V)))
theorem lift_full_normal (A:L≃L[ℝ]M) (B:U→L[ℝ]M) (C:L→L[ℝ]V) (D:U→L[ℝ]V)
 (n:V→L[ℝ]ℝ) (l:L) (u:U):
 fullNormal A C n (fullBlock A.toContinuousLinearMap B C D (l,u))=n (schur A B C D u):=by
 rw [fullBlock_apply,schur_apply]
 change n (C l+D u-C (A.symm (A l+B u)))=n _
 rw [map_add,A.symm_apply_apply,map_add]
 congr 1
 abel
/-- For a genuine augmented fold direction, the eliminated lower component
and the full target-normal evaluation are exactly the Schur residual. -/
theorem full_kernel_and_normal (A:L≃L[ℝ]M) (B:U→L[ℝ]M) (C:L→L[ℝ]V) (D:U→L[ℝ]V)
 (n:V→L[ℝ]ℝ) (k:U) (hk:schur A B C D k=0)
 (hn:∀u,n (schur A B C D u)=0) (d:M×V)
 (hd:n (d.2-C (A.symm d.1))≠0):
 fullBlock A.toContinuousLinearMap B C D (-(A.symm (B k)),k)=0 ∧
 (∀x,fullNormal A C n (fullBlock A.toContinuousLinearMap B C D x)=0) ∧
 fullNormal A C n d≠0:=by
 refine ⟨?_,?_,hd⟩
 · rw [schur_lower_lift,hk];rfl
 · rintro ⟨l,u⟩;rw [lift_full_normal,hn]
#print axioms schur_full_bijective
#print axioms full_kernel_and_normal
end
end StructureCompetition.Physical45.CompensationRoots
