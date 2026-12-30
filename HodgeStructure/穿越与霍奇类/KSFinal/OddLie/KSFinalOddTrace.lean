import KSFinalOddCoefficient

namespace KSFinal
noncomputable section
namespace OddLie


variable {J I : Type} [Fintype J] [DecidableEq J] [DecidableEq I]
    (F : Family ℚ I (Mat J))

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

theorem two_sign (p i k : I) (hi : i≠k) :
    F.τ p (F.E i*F.E k)=if p∈({i,k}:Finset I) then -(F.E i*F.E k) else F.E i*F.E k := by
  rw [F.τ_mul,F.τ_letter,F.τ_letter]
  by_cases h : p=i
  · subst p;simp [hi]
  by_cases h' : p=k
  · subst p;simp [hi.symm]
  simp [h,h']

theorem offdiag (i k u v : I) (hi : i≠k) (hu : u≠v)
    (h : ¬(i=u ∧ k=v)) (h' : ¬(i=v ∧ k=u)) :
    Matrix.trace (F.E i*F.E k * (F.E u*F.E v))=0 := by
  have hn : ¬∀ p, p∈({i,k}:Finset I) ↔ p∈({u,v}:Finset I) := by
    intro hs
    have h1 : i=u ∨ i=v := by simpa using ((hs i).mp (by simp))
    have h2 : k=u ∨ k=v := by simpa using ((hs k).mp (by simp))
    rcases h1 with ha|ha <;> rcases h2 with hb|hb
    · exact hi (ha.trans hb.symm)
    · exact h ⟨ha,hb⟩
    · exact h' ⟨ha,hb⟩
    · exact hi (ha.trans hb.symm)
  obtain ⟨p,hp⟩ := not_forall.mp hn
  apply F.trace_odd (Forms.tr ℚ J) Matrix.trace_mul_comm p
  rw [F.τ_mul,two_sign F p i k hi,two_sign F p u v hu]
  by_cases he : p∈({i,k}:Finset I)
  · have hh : p∉({u,v}:Finset I) := fun hm => hp ⟨fun _ => hm,fun _ => he⟩
    rw [ite_eq_left he,ite_eq_right hh,neg_mul]
  have hh : p∈({u,v}:Finset I) := Classical.byContradiction fun hm =>
    hp ⟨fun a => False.elim (he a),fun a => False.elim (hm a)⟩
  rw [ite_eq_right he,ite_eq_left hh,mul_neg]

theorem component_pair [Nonempty J] (i k u v : I) (hu : u≠v) :
    component F i k (F.E u*F.E v)=
      (if i=u ∧ k=v then F.E u*F.E v else 0) +
      (if i=v ∧ k=u then F.E u*F.E v else 0) := by
  by_cases h : i=u ∧ k=v
  · obtain ⟨rfl,rfl⟩ := h
    simp [hu,component_self F _ _ hu]
  rw [ite_eq_right h,zero_add]
  by_cases h' : i=v ∧ k=u
  · rw [ite_eq_left h',h'.1,h'.2,component_flip,component_self F _ _ hu]
  rw [ite_eq_right h',component]
  split
  · rfl
  next hi =>
    rw [LinearMap.smul_apply,rankOne_val,offdiag F i k u v hi hu h h',zero_smul,smul_zero]

variable [Fintype I]

def traceProj : Op J := (2:ℚ)⁻¹ • (∑ i, ∑ k, component F i k)

theorem traceProj_val (x : Mat J) :
    traceProj F x = (2:ℚ)⁻¹ • (∑ i, ∑ k, component F i k x) := by
  simp only [traceProj,LinearMap.smul_apply,LinearMap.sum_apply]

theorem traceProj_two [Nonempty J] (u v : I) (hu : u≠v) :
    traceProj F (F.E u*F.E v)=F.E u*F.E v := by
  rw [traceProj_val]
  simp only [fun i k => component_pair F i k u v hu,ite_and,Finset.sum_add_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [← two_smul ℚ,inv_smul_smul₀ (by norm_num : (2:ℚ)≠0)]

theorem traceProj_range (x : Mat J) : traceProj F x∈two F := by
  rw [traceProj_val]
  exact (two F).smul_mem _ ((two F).sum_mem fun _ _ =>
    (two F).sum_mem fun _ _ => component_mem F _ _ _)

theorem traceProj_fix [Nonempty J] (x : Mat J) (hx : x∈two F) : traceProj F x=x := by
  have hh : two F ≤ LinearMap.ker (traceProj F - 1) := by
    apply (rotations_in F _).mpr
    intro i k hi
    rw [LinearMap.mem_ker,LinearMap.sub_apply,one_apply_eq_self,traceProj_two F i k hi,sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hh hx))

theorem recover_casimir [Nonempty J] :
    (Fintype.card J:ℚ) • shuffleMap (traceProj F) = casimir F := by
  apply LinearMap.ext
  intro x
  rw [traceProj,map_smul,smul_comm,LinearMap.smul_apply,casimir_val]
  simp only [map_sum,LinearMap.smul_apply,LinearMap.sum_apply,Finset.smul_sum,
    component_shuffle F]

end OddLie
end
end KSFinal
