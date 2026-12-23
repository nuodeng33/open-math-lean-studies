module

public import StructureCompetition.ProjectionAxis.Radial

/-! Pick one direction in any prescribed nonempty open cone, including the case of an empty family. -/
@[expose] public section
namespace StructureCompetition.ProjectionAxis
open Polynomial RealProjection SemiGeometry Filter Topology
open scoped Polynomial Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem open_nonzero (p : PolyRing E) (hp : p ≠ 0) (U : Set E)
    (op : IsOpen U) (ne : U.Nonempty) : ∃ x ∈ U, point x p ≠ 0 := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy⟩ : ∃ y, point y p ≠ 0 := by
    by_contra! bad
    exact hp (Subtype.ext (funext bad))
  let line := fun t : ℝ => x+t • (y-x)
  have map : PMap line :=
    (PMap.const x).add (PMap.smul IsPoly.real (PMap.const _))
  obtain ⟨q,eq⟩ := real_polynomial (IsPoly.comp (f:=p.val) p.property map)
  have qne : q ≠ 0 := by
    intro e
    have he := eq 1
    simp only [e,eval_zero,line,one_smul,add_sub_cancel] at he
    exact hy he
  have cont : Continuous line := by unfold line;fun_prop
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp (op.preimage cont) 0 (by simpa [line] using hx)
  by_contra! no
  apply Set.Ioo_infinite hδ
  refine q.roots.toFinset.finite_toSet.subset ?_
  intro t ht
  have mem : t ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
    exact ht.2
  apply Multiset.mem_toFinset.mpr
  rw [mem_roots qne,IsRoot,← eq]
  exact no _ (h mem)

theorem choose_direction (S : Finset (PolyRing E)) (U : Set E) (op : IsOpen U)
    (ne : U.Nonempty) : ∃ v ∈ U, ∀ p ∈ S, p ≠ 0 → point v (radial p).leadingCoeff ≠ 0 := by
  induction S using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨v,hv⟩ := ne
    exact ⟨v,hv,by simp⟩
  | @insert p S _ ih =>
    by_cases hz : p = 0
    · obtain ⟨v,hv,h⟩ := ih U op ne
      refine ⟨v,hv,?_⟩
      intro q hq nq
      rcases Finset.mem_insert.mp hq with rfl|h'
      · exact (nq hz).elim
      exact h q h' nq
    let g := (radial p).leadingCoeff
    have c : Continuous (fun x : E => point x g) :=
      poly_continuous (f:=g.val) g.property
    obtain ⟨x,hx,hg⟩ := open_nonzero g (radial_nonzero hz) U op ne
    obtain ⟨v,⟨hv,hvg⟩,h⟩ := ih (U ∩ {v | point v g ≠ 0})
      (op.inter (isOpen_ne_fun c continuous_const)) ⟨x,hx,hg⟩
    refine ⟨v,hv,?_⟩
    intro q hq nq
    rcases Finset.mem_insert.mp hq with rfl|h'
    · exact hvg
    exact h q h' nq

abbrev Base (n : ℕ) := Fin n → ℝ

theorem axis (n : ℕ) (dim : Module.finrank ℝ E = n+1) (S : Finset (PolyRing E)) :
    ∃ (e : (Base n × ℝ) ≃L[ℝ] E) (v : E),
      (∀ x t, e (x,t) = e (x,0) + t • v) ∧
      ∀ p ∈ S, p ≠ 0 → point v (radial p).leadingCoeff ≠ 0 := by
  have rank : Module.finrank ℝ (Base n × ℝ) = Module.finrank ℝ E := by
    simp [Base,Module.finrank_prod,dim]
  let u := (LinearEquiv.ofFinrankEq _ _ rank).toContinuousLinearEquiv
  have non : {v : E | (u.symm v).2 ≠ 0}.Nonempty :=
    ⟨u (0,1),by simp⟩
  obtain ⟨v,hv,h⟩ := choose_direction S _
    (isOpen_ne_fun (continuous_snd.comp u.symm.continuous) continuous_const) non
  let L : Base n × ℝ →ₗ[ℝ] E :=
    (u.toLinearEquiv.toLinearMap.comp (LinearMap.inl ℝ (Base n) ℝ)).comp
      (LinearMap.fst ℝ _ _) + (LinearMap.snd ℝ _ _).smulRight v
  have inj : Function.Injective L := by
    rintro ⟨x,s⟩ ⟨y,t⟩ he
    change u (x,0) + s • v = u (y,0) + t • v at he
    have low := congrArg (fun a => (u.symm a).2) he
    simp only [map_add,map_smul,ContinuousLinearEquiv.symm_apply_apply,Prod.snd_add,
      Prod.smul_snd,smul_eq_mul,zero_add] at low
    have st : s = t := mul_right_cancel₀ hv low
    subst t
    have xy : (x,(0:ℝ)) = (y,0) := u.injective (add_right_cancel he)
    have e1 : x = y := congrArg Prod.fst xy
    subst y
    rfl
  have bij : Function.Bijective L :=
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank).mp inj⟩
  refine ⟨(LinearEquiv.ofBijective L bij).toContinuousLinearEquiv,v,?_,h⟩
  intro x t
  change u (x,0) + t • v = u (x,0) + (0:ℝ) • v + t • v
  rw [zero_smul,add_zero]

end
end StructureCompetition.ProjectionAxis
