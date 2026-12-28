import FamilyBoundGraph

/-! Upper dimension of all completing-square expressions. The output
scalar is counted explicitly, so this statement is about ordinary
coefficients with no assumption that a target is monic. -/
namespace MF25.FullOrbit.FamilyBound
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open MultiplicationBudget.DropUnion StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {h n d s r f : ℕ} {A : Set E} {V : E → Reg}

def mean (m : Model s) : ℝ[X] := (∑ i : Fin s, C (m i) * X^i.val) + X^s

theorem mean_eq {M : ℝ[X]} (hm : M.Monic) (hs : M.natDegree=s) :
    mean (fun i : Fin s => M.coeff i.val) = M := by
  unfold mean
  rw [Fin.sum_univ_eq_sum_range (fun i => C (M.coeff i)*X^i) s]
  have e := M.as_sum_range_C_mul_X_pow
  rw [hs,Finset.sum_range_succ,← hs,coeff_natDegree,hm.leadingCoeff,map_one,one_mul] at e
  exact hs ▸ e.symm

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

theorem rows {m : ℕ} {a : F → Model m} (ha : PMap a) :
    IsPolyRows (fun x => ∑ i : Fin m, C (a x i) * X^i.val) := by
  intro k
  simp only [finsetSum_coeff,coeff_C_mul]
  exact IsPoly.sum _ (z:=fun i x => a x i * (X^i.val : ℝ[X]).coeff k)
    fun i _ => ((isPoly_coord i).comp ha).mul (.const _)

abbrev Input (E : Type*) (h d s : ℕ) := (Chart E h d × Model s) × ℝ

def output (r : ℕ) (z : Input E h d s) : VectorAt r :=
  vector r (C z.2 * ((mean z.1.2)^2 - (polynomial z.1.1.2.1)^2) + polynomial z.1.1.2.2)

omit [FiniteDimensional ℝ E] in
theorem output_poly : PMap (output (E:=E) (h:=h) (d:=d) (s:=s) r) := by
  have hl : IsPoly (fun z : Input E h d s => z.2) := PMap.snd.scalar
  have hm : PMap (fun z : Input E h d s => z.1.2) := PMap.snd.comp PMap.fst
  have ht : PMap (fun z : Input E h d s => z.1.1.2) :=
    PMap.snd.comp (PMap.fst.comp PMap.fst)
  have hM : IsPolyRows (fun z : Input E h d s => mean z.1.2) :=
    isPolyRows_add (rows hm) (isPolyRows_const _)
  have hN : IsPolyRows (fun z : Input E h d s => polynomial z.1.1.2.1) :=
    rows (PMap.fst.comp ht)
  have hK : IsPolyRows (fun z : Input E h d s => polynomial z.1.1.2.2) :=
    rows (PMap.snd.comp ht)
  have H := isPolyRows_add (isPolyRows_mul (isPolyRows_C hl)
    (isPolyRows_sub (isPolyRows_mul hM hM) (isPolyRows_mul hN hN))) hK
  apply pmap_real_pi
  intro i
  simpa only [output,vector,pow_two] using H i.val

def chartDomain (A : Set E) (V : E → Reg) (s : ℕ) (a : Labels h d) : Set (Input E h d s) :=
  (graph A V a ×ˢ Set.univ) ×ˢ Set.univ

def room (A : Set E) (V : E → Reg) (s r : ℕ) (a : Labels h d) : Set (VectorAt r) :=
  output r '' chartDomain A V s a

theorem room_bounds (ha : Semi (fun x => x ∈ A)) (hi : Semi (incidence (h:=h) A V))
    (s r : ℕ) (a : Labels h d) :
    Semi (fun y => y ∈ room A V s r a) ∧
    dimension (room A V s r a) ≤ dimension A + d + d + 1 + s + 1 := by
  have he : Semi (fun z => z ∈ chartDomain A V s a) := by
    apply ((graph_semi hi a).preimage (show PMap (fun z : Input E h d s => z.1.1) from
      PMap.fst.comp PMap.fst)).congr
    intro z
    simp [chartDomain]
  refine ⟨semi_image he output_poly,(dimension_pmap_image_le he output_poly).trans ?_⟩
  exact (dimension_prod_univ_real_le (graph A V a ×ˢ (Set.univ : Set (Model s)))).trans
    (Nat.add_le_add_right ((dimension_prod_univ_model_le s (graph A V a)).trans
      (Nat.add_le_add_right (graph_dimension ha hi a) s)) 1)

def envelope (A : Set E) (V : E → Reg) (h d s r : ℕ) : Set (VectorAt r) :=
  ⋃ a : Labels h d, room A V s r a

theorem envelope_dimension (ha : Semi (fun x => x ∈ A)) (hi : Semi (incidence (h:=h) A V))
    (d s r : ℕ) :
    dimension (closure (envelope A V h d s r)) ≤ dimension A + d + d + 1 + s + 1 := by
  have hall := room_bounds ha hi s r (d:=d)
  have hsemi : Semi (fun y => y ∈ envelope A V h d s r) := by
    apply (Semi.some_finite (p:=fun a y => y ∈ room A V s r a) (fun a => (hall a).1)).congr
    intro y
    exact Set.mem_iUnion.symm
  exact (dimension_closure_le hsemi).trans
    (dimension_iUnion_fintype_le _ (fun a => (hall a).1) (fun a => (hall a).2))

#print axioms output_poly
#print axioms envelope_dimension
end
end MF25.FullOrbit.FamilyBound
