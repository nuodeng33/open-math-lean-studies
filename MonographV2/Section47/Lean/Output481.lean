import Ch4Geom.M001
import Ch4.TaylorBranches

/-! The normalized incidence polynomial is dominant for all three shapes.
A certified open ball of outputs supplies a single independent value.
Independence then transfers to every independent choice of all 33 inputs. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology Polynomial Metric MatrixCertificates.Dyadic
open LowFlags
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

theorem incidence_of_wire481 (s : Rank32.Shape) (p : Fin 35 → ℝ) :
    ∃ w : Point33, normIncidence33 s w = chartShape s p := by
  let u := reparam35To25 s p
  let f := Rank32.wire s (fun j => C (p j)) X
  have hm : f ∈ Submodule.span ℝ (range (normPolyBasis25 s u)) := by
    rw [show Submodule.span ℝ (range (normPolyBasis25 s u)) =
      Submodule.span ℝ (range (wirePolyBasis35 s p)) from
      (span_wirePolyBasis35_eq_normPolyBasis25 s p).symm]
    exact wire_mem_span_wirePolyBasis35 s p
  have hm' : polyToE32 f ∈ Submodule.span ℝ (range (normBasis25 s u)) := by
    have h : polyToE32 f ∈ Submodule.map polyToE32
        (Submodule.span ℝ (range (normPolyBasis25 s u))) := ⟨f,hm,rfl⟩
    rw [Submodule.map_span,← Set.range_comp] at h
    exact h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm'
  refine ⟨Fin.append u c,(normIncidence33_span s u c).trans (hc.trans ?_)⟩
  exact funext fun i => (chartShape_actual s p i).symm

theorem independent_output481 (s : Rank32.Shape) (w : Point33)
    (hi : AlgebraicIndependent ℚ w) : AlgebraicIndependent ℚ (normIncidence33 s w) := by
  obtain ⟨d,δ,G,hδ,hG⟩ := three_regular_branches s
  obtain ⟨y,hy,hy'⟩ := dense_iff_inter_open.mp (OrderedB.independent_dense (n:=33))
    (ball center δ) isOpen_ball ⟨center,mem_ball_self hδ⟩
  obtain ⟨z,hz⟩ := incidence_of_wire481 s (Cubic32.par d (G y))
  have he : normIncidence33 s z = y := hz.trans (hG y hy).1.2.1
  have hF : AlgebraicIndependent ℚ (normEvalMP33 s) := by
    apply AlgebraicIndependent.of_comp (MvPolynomial.aeval z)
    change AlgebraicIndependent ℚ (polynomialCoords33 (normEvalMP33 s) z)
    rw [← normIncidence33_eq,he]
    exact hy'
  have inj : Function.Injective (MvPolynomial.aeval w : OrderedB.MP 33 →ₐ[ℚ] ℝ) := hi
  rw [normIncidence33_eq]
  exact hF.map (f:=MvPolynomial.aeval w) inj.injOn

theorem output_fixed481 (s : Rank32.Shape) (w : Point33) :
    matVec33 (normProj25 s (normGatePart33 w)) (normIncidence33 s w) = normIncidence33 s w := by
  rw [← mem_subspaceOfProj_iff,normProj25_subspace]
  have eq := normIncidence33_span s (normGatePart33 w) (normReadPart33 w)
  rw [show Fin.append (normGatePart33 w) (normReadPart33 w)=w from Fin.append_castAdd_natAdd] at eq
  rw [eq]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

theorem positive_input481 (s : Rank32.Shape) {U : Set (Fin 25 → ℝ)}
    (hu : IsOpen U) (ne : U.Nonempty) :
    ∃ w : Point33, normGatePart33 w ∈ U ∧ 0 < normIncidence33 s w (Fin.last 32) ∧
      AlgebraicIndependent ℚ w := by
  have cm : Continuous (normIncidence33 s) := by
    rw [normIncidence33_eq]
    exact continuous_iff_continuousAt.mpr fun x => (strictPolynomialCoords33 _ x).continuousAt
  have cg : Continuous (normGatePart33 (R:=ℝ)) :=
    continuous_pi fun i => continuous_apply (Fin.castAdd 8 i)
  let V := {w : Point33 | normGatePart33 w ∈ U ∧ 0 < normIncidence33 s w (Fin.last 32)}
  have hv : IsOpen V := (hu.preimage cg).inter
    (isOpen_lt (show Continuous (fun _ : Point33 => (0:ℝ)) from continuous_const) ((continuous_apply (Fin.last 32)).comp cm))
  have hn : V.Nonempty := by
    obtain ⟨u,h⟩ := ne
    refine ⟨normCanonicalInput s u (fun _ => 1),?_,?_⟩
    · rwa [normCanonical_gate]
    have eq : normPivotIndex s 7 = Fin.last 32 := by cases s <;> rfl
    have top : normIncidence33 s (normCanonicalInput s u (fun _ => 1)) (normPivotIndex s 7)=1 :=
      congrFun (normCanonical_pivot s u (fun _ => 1)) 7
    rw [←eq,top]
    exact zero_lt_one
  obtain ⟨w,h,j⟩ := dense_iff_inter_open.mp OrderedB.independent_dense V hv hn
  exact ⟨w,h.1,h.2,j⟩

#print axioms incidence_of_wire481
#print axioms independent_output481
#print axioms output_fixed481
#print axioms positive_input481
end
end MultiplicationBudget.DropUnion.Twisted481
