import OrbitPrograms
import OrbitZeroAffine

/-! Moving a prefix means moving all of its registers by the same change of input. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000


variable {V : Reg} {j r : ℕ} {p : ℝ[X]}

theorem reach_iff : reach V j p ↔
    ∃ a b : ℝ, a ≠ 0 ∧ line (V.map (linearAffine a b)) j p := by
  constructor
  · rintro ⟨q,⟨U,g,h⟩,a,b,ha,rfl⟩
    exact ⟨a,b,ha,_,map_program_affine g a b,⟨q,h,rfl⟩⟩
  rintro ⟨a,b,ha,U,g,h⟩
  have back := map_program_affine g a⁻¹ (-b/a)
  have e : (V.map (linearAffine a b)).map (linearAffine a⁻¹ (-b/a)) = V := by
    ext q
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rwa [linearAffine_left_inverse a b ha]
    exact fun hq => ⟨_,⟨q,hq,rfl⟩,linearAffine_left_inverse a b ha q⟩
  rw [e] at back
  exact ⟨_,⟨_,back,⟨p,h,rfl⟩⟩,a,b,ha,linearAffine_inverse a b ha p⟩

private lemma affine_initial {q : ℝ[X]} (a b : ℝ) (hq : q ∈ initial) :
    linearAffine a b q ∈ initial := by
  have le : initial ≤ initial.comap (linearAffine a b) := by
    apply augment_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    · change (X : ℝ[X]).comp (C a*X+C b) ∈ initial
      rw [X_comp]
      exact initial.add_mem (mul_C_mem _ initial_X)
        (by simpa only [mul_one] using mul_C_mem b initial_one)
    · change (1 : ℝ[X]).comp (C a*X+C b) ∈ initial
      simpa only [one_comp] using initial_one
  exact le hq

theorem initial_map {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    initial.map (linearAffine a b) = initial := by
  apply le_antisymm
  · rintro _ ⟨q,hq,rfl⟩
    exact affine_initial a b hq
  exact fun q hq => ⟨_,affine_initial _ _ hq,linearAffine_inverse a b ha q⟩

theorem reach.program (h : reach V j p) {m : ℕ} (g : Program initial m V) :
    line initial (m+j) p := by
  obtain ⟨a,b,ha,U,k,hp⟩ := reach_iff.mp h
  have first := map_program_affine g a b
  rw [initial_map ha] at first
  exact ⟨U,compose_program first k,hp⟩

theorem reach.pad (h : reach V j p) {n : ℕ} (le : j ≤ n) : reach V n p := by
  obtain ⟨q,hq,a,b,ha,rfl⟩ := h
  exact ⟨_,hq.pad le,a,b,ha,rfl⟩

theorem attainable_zero (W : Reg) (n : ℕ) :
    attainable W 0 n = OrbitZero.image (fun q => q ∈ W) n := by
  ext x
  constructor
  · rintro ⟨_,hd,hn,⟨q,hq,a,b,ha,rfl⟩,hv⟩
    exact ⟨q,line_zero.mp hq,(OrbitZero.degree_move q ha b).symm.trans hd,
      fun e => hn (by rw [e,zero_comp]),a,b,ha,hv⟩
  rintro ⟨q,hq,hd,hn,a,b,ha,hv⟩
  refine ⟨OrbitZero.move q a b,(OrbitZero.degree_move q ha b).trans hd,?_,
    ⟨q,line_zero.mpr hq,a,b,ha,rfl⟩,hv⟩
  intro e
  apply hn
  rw [←OrbitZero.undo q ha b,e,OrbitZero.move,zero_comp]

theorem in_domain : attainable V j r ⊆ domain r := by
  rintro _ ⟨p,hp,hn,_,rfl⟩
  change p.coeff r ≠ 0
  rw [←hp]
  exact leadingCoeff_ne_zero.mpr hn

#print axioms reach_iff
#print axioms reach.program
#print axioms attainable_zero
#print axioms in_domain
end
end MF25.FullOrbit
