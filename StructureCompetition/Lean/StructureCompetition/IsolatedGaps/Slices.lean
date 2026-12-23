module

public import StructureCompetition.IsolatedGaps.Separation

/-! A finite-dimensional existential description of the full affine orbit of each slice. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection
open scoped Polynomial
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {p q : E → ℝ[X]}

omit [AddCommGroup E] [Module ℝ E] in
lemma Short.substitute (hp : Short p) (hq : Short q) :
    Short (fun t => (p t).comp (q t)) := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨m,hm⟩ := hq
  refine ⟨n*m,fun x => ?_⟩
  rw [natDegree_comp]
  exact Nat.mul_le_mul (hn x) (hm x)

omit [AddCommGroup E] [Module ℝ E] in
lemma short_affine (a b : E → ℝ) : Short (fun x => affine (a x) (b x)) := by
  refine ⟨1,fun x => (natDegree_add_le ..).trans ?_⟩
  apply max_le
  · exact (natDegree_C_mul_le ..).trans_eq natDegree_X
  rw [natDegree_C];decide

theorem semi_related (hp : Rows p) (hd : Short p) (hq : Rows q) (he : Short q) :
    Semi (fun x => Related (p x) (q x)) := by
  let T := E × (ℝ × ℝ × ℝ)
  let a (x : T) := x.2.1
  let b (x : T) := x.2.2.1
  let r (x : T) := x.2.2.2
  have ha : IsPoly a := (PMap.fst.comp PMap.snd).scalar
  have hb : IsPoly b := (PMap.fst.comp (PMap.snd.comp PMap.snd)).scalar
  have hr : IsPoly r := (PMap.snd.comp (PMap.snd.comp PMap.snd)).scalar
  have hf : Rows (fun x => affine (a x) (b x)) :=
    ((Rows.fixed X).scale ha).add (Rows.scalar hb)
  have hv := comp_rows (hp.pull PMap.fst) (hd.pull Prod.fst) hf
  have hu := (hd.pull Prod.fst).substitute (short_affine a b)
  have hz := ((hq.pull PMap.fst).sub (hv.scale hr)).zero_test
    ((he.pull Prod.fst).sub (hu.scale r))
  refine (ha.zero.neg.and (hr.zero.neg.and hz)).exists_vector.congr ?_
  intro x
  constructor
  · rintro ⟨⟨i,j,k⟩,h₁,h₂,h₃⟩
    exact ⟨i,j,k,h₁,h₂,sub_eq_zero.mp h₃⟩
  rintro ⟨i,j,k,h₁,h₂,h₃⟩
  exact ⟨(i,j,k),h₁,h₂,sub_eq_zero.mpr h₃⟩

theorem full_slices (l : Level) (c : ℝ) (Y : ℝ[X]) :
    Full l c Y ↔
      (∃ u : Space l, Related (encode l 0 u) Y) ∨
      ∃ u ∈ exactImage l c, Related (encode l 1 u) Y := by
  constructor
  · rintro ⟨Q,hq,hd,he⟩
    have hh := l.degree_pos
    have ht := nonzero_lead hd (by omega)
    let U := C ((Q.coeff l.degree)⁻¹) * Q
    have hi : InImage l c U := hq.scale _
    have hu : U.natDegree = l.degree := (natDegree_C_mul (inv_ne_zero ht)).trans hd
    have hv : U.coeff l.degree = 1 :=
      (coeff_C_mul ..).trans (inv_mul_cancel₀ ht)
    have hr : Related U Y := (related_scale (inv_ne_zero ht) Q).symm.trans he
    rcases (extended_iff hu hv c).mp hi with ⟨z,g,h⟩|⟨z,g,h,_⟩
    · exact Or.inl ⟨decode l U,by rwa [h.encode_decode]⟩
    exact Or.inr ⟨decode l U,by rwa [exactImage,Set.mem_ofPred_eq,h.encode_decode],
      by rwa [h.encode_decode]⟩
  rintro (⟨u,he⟩|⟨u,hu,he⟩)
  · have hy := encode_head l 0 u
    exact ⟨_,Covered.exact (Or.inl ⟨_,_,hy⟩),hy.degree,he⟩
  exact ⟨_,hu,(encode_head l 1 u).degree,he⟩

end

end StructureCompetition.IsolatedGaps
