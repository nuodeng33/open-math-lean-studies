module
public import Ch4Geom.M055
public import Mathlib.Analysis.Normed.Module.Connected
public import Ch4Geom.M027
public import Ch4Geom.M001
public import Ch4Geom.M016
public import Ch4Geom.M053
public import Ch4Geom.M054

-- Source ActualChartFinitePunctures
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

/-- Concrete radial parametrization of a chart ball. Used only to derive
path-connected avoidance of the *actual finite other zero set*. -/
def flatChartRadial (x : FlatLocal25) (r : ℝ) (z : FlatLocal25) : FlatLocal25 :=
  x + (r/(1+‖z‖)) • z

private theorem flatChartRadial_norm (x z : FlatLocal25) {r:ℝ} (hr:0<r) :
    ‖flatChartRadial x r z-x‖=r/(1+‖z‖)*‖z‖ := by
  unfold flatChartRadial
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

private theorem flatChartRadial_bound (z : FlatLocal25) {r:ℝ} (hr:0<r) :
    r/(1+‖z‖)*‖z‖<r := by
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : 0<1+‖z‖)).mpr
  nlinarith

theorem flatChartRadial_mem (x z : FlatLocal25) {r:ℝ} (hr:0<r) :
    flatChartRadial x r z∈ball x r := by
  rw [mem_ball,dist_eq_norm,flatChartRadial_norm x z hr]
  exact flatChartRadial_bound z hr

private theorem flatChartRadial_left (x z : FlatLocal25) {r:ℝ} (hr:0<r) :
    (r-‖flatChartRadial x r z-x‖)⁻¹ • (flatChartRadial x r z-x) = z := by
  rw [flatChartRadial_norm x z hr]
  have hd:0<1+‖z‖:=by positivity
  have he:0<r-r/(1+‖z‖)*‖z‖:=sub_pos.mpr (flatChartRadial_bound z hr)
  rw [show flatChartRadial x r z-x=(r/(1+‖z‖)) • z by simp [flatChartRadial]]
  rw [smul_smul]
  have h : (r-r/(1+‖z‖)*‖z‖)⁻¹ * (r/(1+‖z‖))=1 := by
    field_simp [hr.ne',hd.ne',he.ne']
    ring
  rw [h,one_smul]

private theorem flatChartRadial_right (x y : FlatLocal25) {r:ℝ} (_hr:0<r)
    (hy:y∈ball x r) :
    flatChartRadial x r ((r-‖y-x‖)⁻¹ • (y-x))=y := by
  have hy' : ‖y-x‖<r := by simpa only [mem_ball,dist_eq_norm] using hy
  have ht : 0<r-‖y-x‖:=sub_pos.mpr hy'
  have hn : ‖(r-‖y-x‖)⁻¹ • (y-x)‖=(r-‖y-x‖)⁻¹*‖y-x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  unfold flatChartRadial
  rw [hn,smul_smul]
  have hp:0<1+(r-‖y-x‖)⁻¹*‖y-x‖:=by positivity
  have h : (r/(1+(r-‖y-x‖)⁻¹*‖y-x‖))*(r-‖y-x‖)⁻¹=1 := by
    field_simp [ht.ne',hp.ne']
    ring
  rw [h,one_smul]
  abel

/-- A genuine local chart ball in the actual OmegaUnion remains
path-connected after deleting the finite set of other physical zeros.
No assertion about global retained-component connectedness is made. -/
theorem actual_chart_ball_avoids_finite
    (P : FlatLocal25→FlatActualUnionPoint) (U : Set FlatLocal25)
    (hP : ContinuousOn P U) (hinj : Set.InjOn P U)
    (x : FlatLocal25) (r : ℝ) (hr:0<r) (hball:ball x r⊆U)
    (F : Set FlatActualUnionPoint) (hF:F.Finite) :
    IsPathConnected ((P '' ball x r) \ F) := by
  let q:FlatLocal25→FlatActualUnionPoint := P ∘ flatChartRadial x r
  have hc:Continuous (flatChartRadial x r) := by
    unfold flatChartRadial
    have hd : Continuous (fun z:FlatLocal25=>(1:ℝ)+‖z‖) := continuous_const.add continuous_norm
    have hn (z:FlatLocal25) : (1:ℝ)+‖z‖≠0 := ne_of_gt (by positivity)
    exact continuous_const.add ((continuous_const.div hd hn).smul continuous_id)
  have hq:Continuous q := hP.comp_continuous hc
    (fun z=>hball (flatChartRadial_mem x z hr))
  have hqi:Function.Injective q := by
    intro a b h
    have hab:flatChartRadial x r a=flatChartRadial x r b :=
      hinj (hball (flatChartRadial_mem x a hr)) (hball (flatChartRadial_mem x b hr)) h
    have he:=congrArg (fun z:FlatLocal25=>(r-‖z-x‖)⁻¹ • (z-x)) hab
    simpa only [flatChartRadial_left x a hr,flatChartRadial_left x b hr] using he
  have hfinite:(q⁻¹' F).Finite := Set.Finite.preimage hqi.injOn hF
  have hrank : 1<Module.rank ℝ FlatLocal25 := by
    rw [←Module.finrank_eq_rank]
    simp [FlatLocal25]
  have hpc := hfinite.countable.isPathConnected_compl_of_one_lt_rank hrank
  have heq:q '' (q⁻¹' F)ᶜ=(P '' ball x r) \ F := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨flatChartRadial x r z,flatChartRadial_mem x z hr,rfl⟩,hz⟩
    · rintro ⟨⟨y,hy,rfl⟩,hn⟩
      let z := (r-‖y-x‖)⁻¹ • (y-x)
      have hz:q z=P y:=congrArg P (flatChartRadial_right x y hr hy)
      exact ⟨z,by change q z∉F; rwa [hz],hz⟩
  rw [←heq]
  exact hpc.image hq

#print axioms actual_chart_ball_avoids_finite
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source ActualRetainedFiniteAvoidance
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section

private theorem preconnected_delete_singleton_local {X:Type*} [TopologicalSpace X]
    (S:Set X) (a:X) (hS:IsPreconnected S)
    (hlocal:∀ U:Set X,IsOpen U→a∈U→
      ∃ W:Set X,IsOpen W ∧ a∈W ∧ W⊆S∩U ∧
        IsPreconnected (W\{a}) ∧ (W\{a}).Nonempty) :
    IsPreconnected (S\{a}) := by
  classical
  intro u v hu hv hcov huN hvN
  have huS : (S∩u).Nonempty := by
    obtain ⟨b,hb⟩:=huN
    exact ⟨b,hb.1.1,hb.2⟩
  have hvS : (S∩v).Nonempty := by
    obtain ⟨b,hb⟩:=hvN
    exact ⟨b,hb.1.1,hb.2⟩
  by_cases hab : a∈u∩v
  · obtain ⟨W,_,_,hWS,_,hWn⟩:=hlocal (u∩v) (hu.inter hv) hab
    obtain ⟨b,hb⟩:=hWn
    exact ⟨b,⟨(hWS hb.1).1,hb.2⟩,(hWS hb.1).2⟩
  by_cases hac : a∈u∪v
  · have hSc:S⊆u∪v:=by
      intro b hb
      by_cases hba:b=a
      · simpa [hba] using hac
      · exact hcov ⟨hb, hba⟩
    obtain ⟨b,hb⟩:=hS u v hu hv hSc huS hvS
    have hba:b∉({a}:Set X):=by
      intro h
      have he:b=a:=mem_singleton_iff.mp h
      exact hab (he ▸ hb.2)
    exact ⟨b,⟨hb.1,hba⟩,hb.2⟩
  obtain ⟨W,hWo,haW,hWS,hWp,_⟩:=hlocal univ isOpen_univ (mem_univ a)
  have hWcov:W\{a}⊆u∪v:=by
    intro b hb
    exact hcov ⟨(hWS hb.1).1,hb.2⟩
  by_cases hWu:((W\{a})∩u).Nonempty
  · by_cases hWv:((W\{a})∩v).Nonempty
    · obtain ⟨b,hb⟩:=hWp u v hu hv hWcov hWu hWv
      exact ⟨b,⟨(hWS hb.1.1).1,hb.1.2⟩,hb.2⟩
    · have hWu':W\{a}⊆u:=by
        intro b hb
        rcases hWcov hb with h|h
        · exact h
        · exact (hWv ⟨b,hb,h⟩).elim
      have hSc:S⊆(u∪W)∪v:=by
        intro b hb
        by_cases hba:b=a
        · exact Or.inl (Or.inr (by simpa [hba] using haW))
        · rcases hcov (show b∈S\{a} from ⟨hb,hba⟩) with h|h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
      have hnu:(S∩(u∪W)).Nonempty:=by
        obtain ⟨b,hb⟩:=huS
        exact ⟨b,hb.1,Or.inl hb.2⟩
      obtain ⟨b,hb⟩:=hS (u∪W) v (hu.union hWo) hv hSc hnu hvS
      have hba:b∉({a}:Set X):=by
        intro he
        exact hac (Or.inr (mem_singleton_iff.mp he ▸ hb.2.2))
      have hbu:b∈u:=hb.2.1.elim id (fun hbW=>hWu' ⟨hbW,hba⟩)
      exact ⟨b,⟨hb.1,hba⟩,⟨hbu,hb.2.2⟩⟩
  · have hWv':W\{a}⊆v:=by
      intro b hb
      rcases hWcov hb with h|h
      · exact (hWu ⟨b,hb,h⟩).elim
      · exact h
    have hSc:S⊆u∪(v∪W):=by
      intro b hb
      by_cases hba:b=a
      · exact Or.inr (Or.inr (by simpa [hba] using haW))
      · rcases hcov (show b∈S\{a} from ⟨hb,hba⟩) with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    have hnv:(S∩(v∪W)).Nonempty:=by
      obtain ⟨b,hb⟩:=hvS
      exact ⟨b,hb.1,Or.inl hb.2⟩
    obtain ⟨b,hb⟩:=hS u (v∪W) hu (hv.union hWo) hSc huS hnv
    have hba:b∉({a}:Set X):=by
      intro he
      exact hac (Or.inl (mem_singleton_iff.mp he ▸ hb.2.1))
    have hbv:b∈v:=hb.2.2.elim id (fun hbW=>hWv' ⟨hbW,hba⟩)
    exact ⟨b,⟨hb.1,hba⟩,⟨hb.2.1,hbv⟩⟩

/-- Deleting finitely many other physical zeros from a connected retained
locus cannot disconnect it when its actual relative open chart balls
have the original 25-dimensional model. The local chart images, not
arbitrary abstract puncture axioms, provide the neighborhood data. -/
theorem actual_retained_connected_without_finite
    (S:Set FlatActualUnionPoint) (hS:IsPreconnected S)
    (hchart:∀ a∈S,∀ U:Set FlatActualUnionPoint,IsOpen U→a∈U→
      ∃ (P:FlatLocal25→FlatActualUnionPoint) (x:FlatLocal25) (r:ℝ),0<r ∧
        IsOpen (P '' ball x r) ∧ a∈P '' ball x r ∧
        P '' ball x r⊆S∩U ∧ ContinuousOn P (ball x r) ∧ Set.InjOn P (ball x r))
    (F:Finset FlatActualUnionPoint) :
    IsPreconnected (S\(F:Set FlatActualUnionPoint)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hS
  | @insert a F ha ih =>
    have he:S\((insert a F:Finset FlatActualUnionPoint):Set FlatActualUnionPoint)=
        (S\(F:Set FlatActualUnionPoint))\{a}:=by
      ext z
      simp only [Set.mem_sdiff,Finset.coe_insert,Set.mem_insert_iff,Set.mem_singleton_iff,not_or]
      tauto
    rw [he]
    by_cases hm:a∈S\(F:Set FlatActualUnionPoint)
    · apply preconnected_delete_singleton_local _ _ ih
      intro U hU haU
      let U₀:=U∩((F:Set FlatActualUnionPoint)ᶜ)
      have hU₀:IsOpen U₀:=hU.inter F.finite_toSet.isClosed.isOpen_compl
      obtain ⟨P,x,r,hr,hW,haW,hWV,hP,hinj⟩:=hchart a hm.1 U₀ hU₀ ⟨haU,hm.2⟩
      let W:=P '' ball x r
      have hWS:W⊆(S\(F:Set FlatActualUnionPoint))∩U:=by
        intro z hz
        exact ⟨⟨(hWV hz).1,(hWV hz).2.2⟩,(hWV hz).2.1⟩
      have hp:=actual_chart_ball_avoids_finite P (ball x r) hP hinj x r hr subset_rfl
        ({a}:Set FlatActualUnionPoint) (finite_singleton a)
      exact ⟨W,hW,haW,hWS,hp.isConnected.isPreconnected,hp.nonempty⟩
    · have heq:(S\(F:Set FlatActualUnionPoint))\{a}=S\(F:Set FlatActualUnionPoint):=by
        ext z
        constructor
        · intro hz; exact hz.1
        · intro hz
          refine ⟨hz,?_⟩
          intro h
          exact hm (mem_singleton_iff.mp h ▸ hz)
      simpa only [heq] using ih

#print axioms actual_retained_connected_without_finite
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BDivisorPolynomialIncidence
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

/-- The original literal B polynomial frame over any commutative ring.
The 24 slots are precisely the divisor frame convention already proved
equal to the original finite physical projector: no rational J inverse. -/
def literalDivisorBasisR {R:Type*} [CommRing R] (a:Fin 24→R):Fin 8→R[X] :=
  let H:=X^8+C (a 0)*X^6+C (a 1)*X^5+C (a 2)*X^3
  let g:=a 2+a 0*(a 4-a 1)+a 1*(a 3-a 0)
  let T:=X^12+C (a 3)*X^10+C (a 4)*X^9+C g*X^7+C (a 5)*X^6+C (a 6)*X^5+C (a 7)*X^3
  let L:=C (a 12)*X^4+C (a 13)*X^2+C (a 14)*X
  let ψ:=C (a 9)*X^4+C (a 10)*X^2+C (a 11)*X
  let M:=(T+C (a 8)*H+ψ)*(H+L)
  let U:=C (a 19)*T+C (a 18)*H+(C (a 17)*X^4+C (a 16)*X^2+C (a 15)*X)
  let W:=C (a 23)*H+(C (a 22)*X^4+C (a 21)*X^2+C (a 20)*X)
  ![1,X,X^2,X^4,H,T,M,(M+U)*(T+W)]

theorem literalDivisorBasisR_map {R S:Type*} [CommRing R] [CommRing S]
    (f:R→+*S) (a:Fin 24→R) (i:Fin 8):
    (literalDivisorBasisR a i).map f=literalDivisorBasisR (f ∘ a) i:=by
  fin_cases i <;> simp [literalDivisorBasisR,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Function.comp_apply]

theorem literalDivisorBasisR_real (a:Seam24) (i:Fin 8):
    literalDivisorBasisR a i=
      divisorFinitePolyBasis (seam24Prefix a) (a 8) (a 9) (a 10) (a 11)
        (seam24V a) (seam24U a) (seam24W a) i := by
  fin_cases i <;> rfl

def literalDivisorPart33 {R:Type*} (w:Fin 33→R):Fin 24→R:=
  fun j=>w (Fin.castAdd 8 j.succ)

def literalDivisorOutput33 {R:Type*} [CommRing R] (w:Fin 33→R):R[X]:=
  ∑ j:Fin 8,C (normReadPart33 w j)*
    (literalDivisorBasisR (literalDivisorPart33 w) j).comp (X+C (-w 0))

theorem literalDivisorOutput33_map {R S:Type*} [CommRing R] [CommRing S]
    (f:R→+*S) (w:Fin 33→R):
    (literalDivisorOutput33 w).map f=literalDivisorOutput33 (f ∘ w):=by
  unfold literalDivisorOutput33
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_comp,literalDivisorBasisR_map,
    Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,map_neg]
  rfl

def literalDivisorEval33 (k:Fin 33):MvPolynomial (Fin 33) ℚ:=
  (literalDivisorOutput33 MvPolynomial.X).coeff k.val

def literalDivisorIncidence33 (w:Point33):Point33:=
  fun k=>(literalDivisorOutput33 w).coeff k.val

theorem literalDivisorEval33_exact (w:Point33) (k:Fin 33):
    MvPolynomial.aeval w (literalDivisorEval33 k)=literalDivisorIncidence33 w k:=by
  let f:MvPolynomial (Fin 33) ℚ→+*ℝ:=(MvPolynomial.aeval w).toRingHom
  change f ((literalDivisorOutput33 MvPolynomial.X).coeff k.val)=_
  rw [←Polynomial.coeff_map,literalDivisorOutput33_map]
  have he:f ∘ (MvPolynomial.X : Fin 33→MvPolynomial (Fin 33) ℚ)=w:=
    funext (fun i=>MvPolynomial.aeval_X w i)
  rw [he]
  rfl

/-- At any original generic target the actual full physical incidence
derivative is invertible in literal, nonsingular divisor coordinates,
not merely in a chosen graph of the raw normalized gates. -/
theorem strictLiteralDivisorIncidence33 (w:Point33)
    (h:AlgebraicIndependent ℚ (literalDivisorIncidence33 w)):
    ∃ A:Point33≃L[ℝ] Point33,
      HasStrictFDerivAt literalDivisorIncidence33 A.toContinuousLinearMap w := by
  have he:literalDivisorIncidence33=polynomialCoords33 literalDivisorEval33:=by
    funext v k
    exact (literalDivisorEval33_exact v k).symm
  rw [he] at h ⊢
  exact ⟨_,strictPolynomialDerivativeEquiv33 literalDivisorEval33 w h⟩

#print axioms literalDivisorBasisR_real
#print axioms strictLiteralDivisorIncidence33
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BDivisorActualOpenDomain
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Filter
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

def divisorCenteredPoint (a:Seam24) : BCenteredOrdinary :=
  ⟨⟨divisor24Proj a,(divisor24Proj_ordinary_center a).1⟩,
    (divisor24Proj_ordinary_center a).2⟩

theorem continuous_divisorCenteredPoint : Continuous divisorCenteredPoint :=
  (continuous_divisor24Proj.subtype_mk _).subtype_mk _

/-- Shrink the actual quantitative divisor chart twice. Its source is now
an ordinary *open* 24-dimensional set, not merely a compact chart with an
arbitrary homeomorphism. The compact outer image controls the genuine
inverse and the smaller actual image forces the inverse into its interior. -/
theorem divisor24_actual_open_homeo :
    ∃ U:Set Seam24,∃ V:Set BCenteredOrdinary,
      IsOpen U ∧ IsOpen V ∧ divisor24Center∈U ∧ divisorCenteredPoint divisor24Center∈V ∧
      ∃ f:U≃ₜ V,∀ x:U,(f x).val=divisorCenteredPoint x.val := by
  obtain ⟨R,hR,hguard⟩:=Metric.mem_nhds_iff.mp divisor24Guard_eventually
  let r:=R/2
  have hr:0<r:=by dsimp [r];positivity
  let H:=closedBall divisor24Center r
  have hH: H⊆{a|divisor24Guard a}:=by
    intro a ha;apply hguard
    exact mem_ball.mpr ((mem_closedBall.mp ha).trans_lt (by dsimp [r]; linarith))
  have hI:InjOn divisor24Proj H:=divisor24Guard_inj.mono hH
  obtain ⟨δ,hδ,he⟩:=divisor24RelativeLocalImage (r/2) (by positivity)
  let U:Set Seam24:=ball divisor24Center r∩divisor24Proj ⁻¹' ball divisorRealCenter δ
  let V:Set BCenteredOrdinary:={P|P.val.val∈ball divisorRealCenter δ}
  have hU:IsOpen U:=isOpen_ball.inter (isOpen_ball.preimage continuous_divisor24Proj)
  have hV:IsOpen V:=isOpen_ball.preimage (continuous_subtypeVal.comp continuous_subtypeVal)
  have hc:divisor24Proj divisor24Center=divisorRealCenter:=by
    exact divisor24Center_exact
  have hUc:divisor24Center∈U:=⟨mem_ball_self hr,by change divisor24Proj divisor24Center∈ball divisorRealCenter δ;rw [hc];exact mem_ball_self hδ⟩
  have hVc:divisorCenteredPoint divisor24Center∈V:=by
    change divisor24Proj divisor24Center∈ball divisorRealCenter δ
    rw [hc];exact mem_ball_self hδ
  let _ : CompactSpace H:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let k:H→(divisor24Proj '' H):=fun x=>⟨divisor24Proj x.val,⟨x.val,x.property,rfl⟩⟩
  have hk:Continuous k:=(continuous_divisor24Proj.comp continuous_subtypeVal).subtype_mk _
  have hkBij:Function.Bijective k:=⟨fun x y he=>Subtype.ext (hI x.property y.property (congrArg Subtype.val he)),
    by rintro ⟨P,a,ha,rfl⟩;exact ⟨⟨a,ha⟩,rfl⟩⟩
  let K:H≃ₜ (divisor24Proj '' H):=Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective k hkBij) hk
  have hK (x:H):(K x).val=divisor24Proj x.val:=rfl
  have hSmall (P:V):∃ a∈closedBall divisor24Center (r/2),divisor24Proj a=P.val.val.val:=by
    have ht:P.val.val.val∈divisorCenteredOrdinary∩ball divisorRealCenter δ:=
      ⟨⟨P.val.val.property,P.val.property⟩,P.property⟩
    rw [he] at ht
    exact ht.1
  have hImg (P:V):P.val.val.val∈divisor24Proj '' H:=by
    obtain ⟨a,ha,he⟩:=hSmall P
    exact ⟨a,(closedBall_subset_closedBall (by linarith : r/2≤r)) ha,he⟩
  let vIn:V→(divisor24Proj '' H):=fun P=>⟨P.val.val.val,hImg P⟩
  have hvIn:Continuous vIn:=(continuous_subtypeVal.comp
    (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  have hBack (P:V):(K.symm (vIn P)).val∈U:=by
    obtain ⟨a,ha,he⟩:=hSmall P
    have haH:a∈H:=(closedBall_subset_closedBall (by linarith : r/2≤r)) ha
    have hh:K ⟨a,haH⟩=vIn P:=Subtype.ext he
    have hKback:K.symm (vIn P)=⟨a,haH⟩:=by rw [←hh,K.symm_apply_apply]
    rw [hKback]
    exact ⟨mem_ball.mpr ((mem_closedBall.mp ha).trans_lt (by linarith)),by change divisor24Proj a∈ball divisorRealCenter δ; rw [he]; exact P.property⟩
  let f : U ≃ₜ V := {
    toFun := fun x => ⟨divisorCenteredPoint x.val,x.property.2⟩
    invFun := fun P => ⟨(K.symm (vIn P)).val,hBack P⟩
    left_inv := fun x => by
      apply Subtype.ext
      let h:x.val∈H:=ball_subset_closedBall x.property.1
      have he:K ⟨x.val,h⟩=vIn ⟨divisorCenteredPoint x.val,x.property.2⟩:=Subtype.ext rfl
      change (K.symm (vIn ⟨divisorCenteredPoint x.val,x.property.2⟩)).val=x.val
      rw [←he,K.symm_apply_apply]
    right_inv := fun P => by
      apply Subtype.ext;apply Subtype.ext;apply Subtype.ext
      exact (hK (K.symm (vIn P))).symm.trans (congrArg Subtype.val (K.apply_symm_apply _))
    continuous_toFun:=(continuous_divisorCenteredPoint.comp continuous_subtypeVal).subtype_mk _
    continuous_invFun := (continuous_subtypeVal.comp (K.symm.continuous.comp hvIn)).subtype_mk _ }
  exact ⟨U,V,hU,hV,hUc,hVc,f,fun x=>rfl⟩

#print axioms divisor24_actual_open_homeo
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BDivisorLiteralPivot
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

def literalFullBasisR {R:Type*} [CommRing R] (u:Fin 25→R) (i:Fin 8):R[X]:=
  (literalDivisorBasisR (fun j:Fin 24=>u j.succ) i).comp (X+C (-u 0))

def literalFullBasis (u:GatePoint25) (i:Fin 8):E32:=polyToE32 (literalFullBasisR u i)

def literalFullProj (u:GatePoint25):Mat33:=
  affineSpaceProj (-u 0) (divisor24Proj (fun j:Fin 24=>u j.succ))

theorem literalFullBasisR_map {R S:Type*} [CommRing R] [CommRing S]
    (f:R→+*S) (u:Fin 25→R) (i:Fin 8):
    (literalFullBasisR u i).map f=literalFullBasisR (f ∘ u) i:=by
  unfold literalFullBasisR
  rw [Polynomial.map_comp,literalDivisorBasisR_map,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,map_neg]
  rfl

private theorem hasCap_shift_monic {P:ℝ[X]} {d:ℕ} (h:HasCap d P)
    (hm:P.coeff d=1) (t:ℝ):
    HasCap d (P.comp (X+C t)) ∧ (P.comp (X+C t)).coeff d=1 := by
  have hn:P.natDegree≤d:=natDegree_le_iff_coeff_eq_zero.mpr h
  have hd:d≤P.natDegree:=le_natDegree_of_ne_zero (hm ▸ one_ne_zero)
  have hnd:P.natDegree=d:=le_antisymm hn hd
  have hc:(P.comp (X+C t)).natDegree=d:=by rw [natDegree_comp,natDegree_X_add_C,mul_one,hnd]
  refine ⟨fun k hk=>coeff_eq_zero_of_natDegree_lt (hc.symm ▸ hk),?_⟩
  rw [←hc,←leadingCoeff,leadingCoeff_comp (by rw [natDegree_X_add_C];decide)]
  rw [show P.leadingCoeff=1 by rw [leadingCoeff,hnd,hm]]
  rw [(monic_X_add_C t).leadingCoeff]
  simp

theorem literalFullBasis_cap (u:GatePoint25) (i:Fin 8):
    HasCap (wirePivotDeg .product20 i) (literalFullBasisR u i) ∧
      (literalFullBasisR u i).coeff (wirePivotDeg .product20 i)=1 := by
  let a:Seam24:=fun j=>u j.succ
  obtain ⟨hc,hm⟩:=divisorFiniteBasis_triangular (seam24Prefix a) (a 8) (a 9) (a 10) (a 11)
    (seam24V a) (seam24U a) (seam24W a) i
  unfold literalFullBasisR
  rw [literalDivisorBasisR_real a i]
  exact hasCap_shift_monic hc hm (-u 0)

def literalPivotMatrix {R:Type*} [CommRing R] (u:Fin 25→R):Matrix (Fin 8) (Fin 8) R:=
  fun i j=>(literalFullBasisR u j).coeff (normPivotIndex .product20 i).val

theorem literalPivotMatrix_det (u:GatePoint25):(literalPivotMatrix u).det=1:=by
  have ht:(literalPivotMatrix u).IsUpperTriangular:=by
    intro i j hij
    change (literalFullBasisR u j).coeff (wirePivotDeg .product20 i)=0
    exact (literalFullBasis_cap u j).1 _ ((wirePolyBasis35_triangular .product20 0).1 hij)
  rw [Matrix.det_of_isUpperTriangular ht]
  apply Finset.prod_eq_one
  intro i _
  exact (literalFullBasis_cap u i).2

theorem literalFullBasis_eq_shift (u:GatePoint25) (i:Fin 8):
    literalFullBasis u i=shiftVecLin (-u 0) (divisor24Basis (fun j=>u j.succ) i):=by
  unfold literalFullBasis literalFullBasisR divisor24Basis divisorFiniteBasis
  rw [←literalDivisorBasisR_real (fun j=>u j.succ) i]
  exact (shiftVec32_poly (-u 0) (hasCap_mono
    ((wirePolyBasis35_triangular .product20 0).2.1 i)
    (by rw [literalDivisorBasisR_real (fun j=>u j.succ) i];exact
      (divisorFiniteBasis_triangular _ _ _ _ _ _ _ _ i).1))).symm

theorem literalFullProj_frame (u:GatePoint25):
    literalFullProj u=projOfFrame (gramSchmidt8 (literalFullBasis u)):=by
  unfold literalFullProj
  change affineSpaceProj (-u 0) (projOfFrame (gramSchmidt8 (divisor24Basis (fun j=>u j.succ))))=_
  let a:Seam24:=fun j=>u j.succ
  have hi:LinearIndependent ℝ (divisor24Basis a):=divisorFiniteBasis_independent _ _ _ _ _ _ _ _
  have he:=affineSpaceProj_basis (-u 0) (divisor24Basis a) hi
  change affineSpaceProj (-u 0) (projOfFrame (gramSchmidt8 (divisor24Basis a)))=_
  rw [he]
  congr 2
  funext i
  exact (literalFullBasis_eq_shift u i).symm

theorem literalDivisorIncidence33_span (u:GatePoint25) (c:Fin 8→ℝ):
    literalDivisorIncidence33 (Fin.append u c)=∑ j:Fin 8,c j•literalFullBasis u j:=by
  funext k
  have hu:literalDivisorPart33 (Fin.append u c)=(fun j=>u j.succ):=by
    funext j
    exact Fin.append_left u c j.succ
  have hc:normReadPart33 (Fin.append u c)=c:=by funext j;exact Fin.append_right u c j
  have h0:(Fin.append u c) 0=u 0:=rfl
  change (literalDivisorOutput33 (Fin.append u c)).coeff k.val=_
  rw [literalDivisorOutput33,hu,hc,h0,finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    literalFullBasis,literalFullBasisR,polyToE32,LinearMap.coe_mk,AddHom.coe_mk]

#print axioms literalPivotMatrix_det
#print axioms literalFullProj_frame
#print axioms literalDivisorIncidence33_span
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BDivisorCanonicalResidual
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxRecDepth 1600
set_option maxHeartbeats 900000

def literalPivotRead {R:Type*} [CommRing R] (u:Fin 25→R) (p:Fin 33→R):Fin 8→R:=
  (literalPivotMatrix u).adjugate *ᵥ (p ∘ normPivotIndex .product20)
def literalCanonicalInput {R:Type*} [CommRing R] (u:Fin 25→R) (p:Fin 33→R):Fin 33→R:=
  Fin.append u (literalPivotRead u p)
def literalResidual33 (p:Point33) (u:GatePoint25):Point33:=
  literalDivisorIncidence33 (literalCanonicalInput u p)-p
def literalResidual25 (p:Point33) (u:GatePoint25):Nonpivot25 .product20→ℝ:=
  fun j=>literalResidual33 p u j.val

theorem literalPivot_output (u:GatePoint25) (c:Fin 8→ℝ):
    literalDivisorIncidence33 (Fin.append u c) ∘ normPivotIndex .product20=literalPivotMatrix u *ᵥ c := by
  rw [literalDivisorIncidence33_span]
  funext i
  change (∑ j:Fin 8,c j • literalFullBasis u j) (normPivotIndex .product20 i)=_
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,literalPivotMatrix,literalFullBasis,polyToE32,LinearMap.coe_mk,AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem literalCanonical_pivot (u:GatePoint25) (p:Point33):
    literalDivisorIncidence33 (literalCanonicalInput u p) ∘ normPivotIndex .product20=
      p ∘ normPivotIndex .product20:=by
  rw [literalCanonicalInput,literalPivot_output,literalPivotRead,Matrix.mulVec_mulVec,
    Matrix.mul_adjugate,literalPivotMatrix_det,one_smul,Matrix.one_mulVec]

theorem literalResidual_pivot_zero (p:Point33) (u:GatePoint25) (j:Fin 8):
    literalResidual33 p u (normPivotIndex .product20 j)=0:=by
  change literalDivisorIncidence33 (literalCanonicalInput u p) (normPivotIndex .product20 j)-p (normPivotIndex .product20 j)=0
  exact sub_eq_zero.mpr (congrFun (literalCanonical_pivot u p) j)

theorem literalFullBasis_independent (u:GatePoint25):LinearIndependent ℝ (literalFullBasis u):=by
  rw [show literalFullBasis u=(fun i=>shiftVecLin (-u 0) (divisor24Basis (fun j=>u j.succ) i)) from
    funext (literalFullBasis_eq_shift u)]
  exact (divisorFiniteBasis_independent _ _ _ _ _ _ _ _).map' (shiftVecLin (-u 0))
    (LinearMap.ker_eq_bot.mpr (shiftVecLin_inj _))

theorem literalFullProj_subspace (u:GatePoint25):
    subspaceOfProj (literalFullProj u)=Submodule.span ℝ (range (literalFullBasis u)):=by
  obtain ⟨hF,hspan⟩:=span_gramSchmidt8 (literalFullBasis_independent u)
  rw [literalFullProj_frame,subspaceOfProj_projOfFrame hF,hspan]

theorem literalFullProj_Gr8 (u:GatePoint25):literalFullProj u∈Gr8:=by
  rw [literalFullProj_frame]
  obtain ⟨hF,_⟩:=span_gramSchmidt8 (literalFullBasis_independent u)
  exact ⟨_,hF,rfl⟩

theorem literalFullProj_fix_basis (u:GatePoint25) (j:Fin 8):
    matVec33 (literalFullProj u) (literalFullBasis u j)=literalFullBasis u j:=by
  rw [←mem_subspaceOfProj_iff,literalFullProj_subspace]
  exact Submodule.subset_span ⟨j,rfl⟩

theorem literalFullProj_pivot (u:GatePoint25):
    (pivotBlock8 (normPivotIndex .product20) (literalFullProj u)).det≠0:=by
  exact pivotBlock8_det_ne_of_basis _ (literalFullProj_Gr8 u) (literalFullProj_fix_basis u)
    (by change (literalPivotMatrix u).det≠0;rw [literalPivotMatrix_det];exact one_ne_zero)

theorem literalResidual_zero_iff (p:Point33) (u:GatePoint25):
    literalResidual33 p u=0↔matVec33 (literalFullProj u) p=p:=by
  rw [←mem_subspaceOfProj_iff,literalFullProj_subspace]
  constructor
  · intro h
    have hh:literalDivisorIncidence33 (Fin.append u (literalPivotRead u p))=p:=sub_eq_zero.mp h
    rw [literalDivisorIncidence33_span] at hh
    rw [←hh]
    exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  · intro hp
    obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
    have he:literalDivisorIncidence33 (Fin.append u c)=p:=(literalDivisorIncidence33_span u c).trans hc
    have h:=congrArg (fun t:Point33=>t ∘ normPivotIndex .product20) he
    rw [literalPivot_output] at h
    have hr:literalPivotRead u p=c:=by
      rw [literalPivotRead,←h,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
        literalPivotMatrix_det,one_smul,Matrix.one_mulVec]
    unfold literalResidual33 literalCanonicalInput
    rw [hr,he,sub_self]

theorem literalResidual25_zero_iff (p:Point33) (u:GatePoint25):
    literalResidual25 p u=0↔literalResidual33 p u=0:=by
  constructor
  · intro h;funext i
    by_cases hi:i∈range (normPivotIndex .product20)
    · obtain ⟨j,rfl⟩:=hi
      exact literalResidual_pivot_zero p u j
    · exact congrFun h ⟨i,hi⟩
  · intro h;funext j;exact congrFun h j.val

#print axioms literalResidual_zero_iff
#print axioms literalFullProj_pivot
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BDivisorCanonicalDerivative
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open MvPolynomial Matrix
noncomputable section
set_option maxHeartbeats 900000

theorem literalPivotMatrix_map {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S) (u:Fin 25→R):
    (literalPivotMatrix u).map f=literalPivotMatrix (f ∘ u):=by
  ext i j
  change f ((literalFullBasisR u j).coeff (normPivotIndex .product20 i).val)=_
  rw [←Polynomial.coeff_map,literalFullBasisR_map]
  rfl

theorem literalPivotRead_map {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S)
    (u:Fin 25→R) (p:Fin 33→R):
    f ∘ literalPivotRead u p=literalPivotRead (f ∘ u) (f ∘ p):=by
  funext i
  change f (((literalPivotMatrix u).adjugate *ᵥ (p ∘ normPivotIndex .product20)) i)=_
  rw [RingHom.map_mulVec]
  have hm:=f.map_adjugate (literalPivotMatrix u)
  change ((literalPivotMatrix u).adjugate).map f=(literalPivotMatrix u |>.map f).adjugate at hm
  rw [hm,literalPivotMatrix_map]
  rfl

theorem literalCanonicalInput_map {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S)
    (u:Fin 25→R) (p:Fin 33→R):
    f ∘ literalCanonicalInput u p=literalCanonicalInput (f ∘ u) (f ∘ p):=by
  funext j
  refine Fin.addCases (m:=25) (n:=8) (fun i=>?_) (fun i=>?_) j
  · simp only [Function.comp_apply,literalCanonicalInput,Fin.append_left]
  · simp only [Function.comp_apply,literalCanonicalInput,Fin.append_right]
    exact congrFun (literalPivotRead_map f u p) i

def literalCanonicalPolys (p:Point33):Fin 33→MvPolynomial (Fin 25) ℝ:=
  literalCanonicalInput MvPolynomial.X (MvPolynomial.C ∘ p)

theorem literalCanonicalPolys_eval (p:Point33) (u:GatePoint25):
    (fun j=>MvPolynomial.eval u (literalCanonicalPolys p j))=literalCanonicalInput u p:=by
  have h:=literalCanonicalInput_map (MvPolynomial.eval u) (MvPolynomial.X : Fin 25→MvPolynomial (Fin 25) ℝ)
    (MvPolynomial.C ∘ p)
  have hu:MvPolynomial.eval u ∘ (MvPolynomial.X : Fin 25→MvPolynomial (Fin 25) ℝ)=u:=
    funext (fun j=>MvPolynomial.eval_X j)
  have hp:MvPolynomial.eval u ∘ ((MvPolynomial.C : ℝ→+*MvPolynomial (Fin 25) ℝ) ∘ p)=p:=
    funext (fun j=>MvPolynomial.eval_C (p j))
  rw [hu,hp] at h
  exact h

theorem literalCanonicalInput_derivative (p:Point33) (u:GatePoint25):
    ∃ W:GatePoint25→L[ℝ]Point33,HasStrictFDerivAt (fun v=>literalCanonicalInput v p) W u:=by
  choose W hW using fun k:Fin 33=>strictRealPolynomial_exists u (literalCanonicalPolys p k)
  have h:HasStrictFDerivAt (fun v k=>MvPolynomial.eval v (literalCanonicalPolys p k)) (ContinuousLinearMap.pi W) u:=
    hasStrictFDerivAt_pi'.mpr hW
  have he:(fun v k=>MvPolynomial.eval v (literalCanonicalPolys p k))=(fun v=>literalCanonicalInput v p):=
    funext (literalCanonicalPolys_eval p)
  rw [he] at h
  exact ⟨_,h⟩

#print axioms literalCanonicalInput_derivative
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
