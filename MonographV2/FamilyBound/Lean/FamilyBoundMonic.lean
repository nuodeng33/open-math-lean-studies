import FamilyBoundMatrix

/-! Exact parameter count in the monic coefficient chart. We also retain
the constant and first readout constraints in the square completion. -/
namespace MF25.FullOrbit.FamilyBound
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open MultiplicationBudget.DropUnion StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {h n d s r f : ℕ} {A : Set E} {V : E → Reg}

def monicImage (A : Set E) (V : E → Reg) (r : ℕ) : Set (VectorAt r) :=
  {v ∈ outputs A V r | v (Fin.last r) = 1}

def unitRoom (A : Set E) (V : E → Reg) (s r : ℕ) (a : Labels h d) : Set (VectorAt r) :=
  (fun z : Chart E h d × Model s => output r (z,1)) ''
    (graph A V a ×ˢ Set.univ)

theorem unitRoom_bounds (ha : Semi (fun x => x ∈ A)) (hi : Semi (incidence (h:=h) A V))
    (s r : ℕ) (a : Labels h d) :
    Semi (fun y => y ∈ unitRoom A V s r a) ∧
    dimension (unitRoom A V s r a) ≤ dimension A + d + d + 1 + s := by
  have he : Semi (fun z : Chart E h d × Model s => z ∈ graph A V a ×ˢ Set.univ) := by
    apply ((graph_semi hi a).preimage PMap.fst).congr
    intro z
    simp
  have hp : PMap (fun z : Chart E h d × Model s => output r (z,1)) :=
    output_poly.comp (PMap.id.prod (PMap.const 1))
  exact ⟨semi_image he hp,(dimension_pmap_image_le he hp).trans
    ((dimension_prod_univ_model_le s (graph A V a)).trans
      (Nat.add_le_add_right (graph_dimension ha hi a) s))⟩

theorem monic_completion {W : Reg} {Y : ℝ[X]} (hd : bounded W h)
    (one : (1 : ℝ[X]) ∈ W) (hr : 3*h<r) (hy : Y.natDegree=r)
    (hm : Y.coeff r=1) (prog : line W 2 Y) :
    ∃ M N K : ℝ[X], M.Monic ∧ r=2*M.natDegree ∧ line W 1 M ∧
      N∈W ∧ N.coeff 0=0 ∧ K∈W ∧ Y=M^2-N^2+K := by
  obtain ⟨l,M,N,K,m,deg,p,hN,h0,hK,eq⟩ := line.completed hd one prog (by omega)
  have q : (N^2).natDegree<r := by rw [natDegree_pow]; have := hd _ hN; omega
  have b : K.natDegree < r := by have := hd _ hK; omega
  have u : (M^2).natDegree=r := by rw [natDegree_pow];omega
  have e : (M^2).coeff r=1 := by rw [←u,coeff_natDegree,(m.pow 2).leadingCoeff]
  rw [eq,coeff_add,coeff_C_mul,coeff_sub,coeff_eq_zero_of_natDegree_lt q,
    coeff_eq_zero_of_natDegree_lt b,e,sub_zero,mul_one,add_zero] at hm
  refine ⟨M,N,K,m,by omega,p,hN,h0,hK,?_⟩
  rw [eq,hm,map_one,one_mul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem unit_cover (ho : Old A V h n) (hr : 3*h<r) :
    monicImage A V r ⊆ ⋃ a : Labels h (n-1), unitRoom A V (r/2) r a := by
  rintro _ ⟨⟨x,hx,Y,hy,_,prog,rfl⟩,lead⟩
  obtain ⟨hd,one,hn⟩ := ho x hx
  obtain ⟨M,N,K,hm,deg,_,hN,h0,hK,eq⟩ := monic_completion hd one hr hy lead prog
  obtain ⟨_,a,hs⟩ := reserve hd one hn
  obtain ⟨z,hz,ez,ek⟩ := chart_cover hx hd hs hN h0 hK
  let m : Model (r/2) := fun i => M.coeff i.val
  have hM : mean m=M := mean_eq hm (by omega)
  refine Set.mem_iUnion.mpr ⟨a,(z,m),⟨hz,Set.mem_univ _⟩,?_⟩
  change vector r (C 1 * ((mean m)^2 - (polynomial z.2.1)^2) + polynomial z.2.2) = vector r Y
  rw [hM,ez,ek,eq,map_one,one_mul]

/-- The monic image and its closure use at most s + (n-1) + n + f
parameters. The definition keeps the leading coefficient fixed at one. -/
theorem monic_dimension (ha : Semi (fun x => x ∈ A)) (hi : Semi (incidence (h:=h) A V))
    (hf : dimension A ≤ f) (ho : Old A V h n) (hr : 3*h<r) :
    dimension (closure (monicImage A V r)) ≤ r/2 + (n-1) + n + f := by
  rcases (monicImage A V r).eq_empty_or_nonempty with he|⟨v,hv⟩
  · rw [he,closure_empty,dimension_empty]
    exact Nat.zero_le _
  have pos := (high_member ho hr hv.1).1
  let U := fun a : Labels h (n-1) => unitRoom A V (r/2) r a
  have hall := unitRoom_bounds ha hi (r/2) r (d:=n-1)
  have hsemi : Semi (fun y => y ∈ ⋃ a, U a) := by
    apply (Semi.some_finite (p:=fun a y => y ∈ U a) (fun a => (hall a).1)).congr
    intro y
    exact Set.mem_iUnion.symm
  apply (dimension_subset_le (closure_mono (unit_cover ho hr))).trans
  apply (dimension_closure_le hsemi).trans
  apply (dimension_iUnion_fintype_le U (fun a => (hall a).1) (fun a => (hall a).2)).trans
  omega

#print axioms monic_completion
#print axioms monic_dimension
end
end MF25.FullOrbit.FamilyBound
