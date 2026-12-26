module

public import RA18.SparseBoundaryCompact

/-! Compare the compact threshold set to genuinely positive weighted
systems. The column rank can drop at a nontrivial zero-weight label. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r n : ℕ} {t : ℝ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}

theorem cut_obstructed {S : Finset ι} {v : ι → ℝ}
    (he : (∑ i ∈ S, v i • moment A i) = ∑ i, w i • moment A i)
    (hb : Obstructed A w) : Obstructed (cut A S) (fun i => v i.val) := by
  classical
  intro T ht
  have hi : Function.Injective (Subtype.val : S → ι) := Subtype.val_injective
  obtain ⟨x,hx,hg⟩ := hb (T.image Subtype.val) ((card_image_of_injective _ hi).trans ht)
  refine ⟨x,hx,?_⟩
  rw [gap,cost,moment_transfer he]
  rw [gap,cost,sum_image hi.injOn] at hg
  exact hg

theorem obstructed_rank (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (ht : ∑ i, w i < 1) (hb : Obstructed A w) : r < Fintype.card ι := by
  have hcard : r ≤ Fintype.card ι := by
    have hi := LinearMap.finrank_le_finrank_of_injective (f := A.mulVecLin) ha
    simpa only [Module.finrank_pi,Fintype.card_fin] using hi
  refine lt_of_le_of_ne hcard fun he => ?_
  obtain ⟨x,hx,hg⟩ := hb univ (card_univ.trans he.symm)
  have hu : (∑ i, w i * ((A *ᵥ x) i)^2) < ∑ i, ((A *ᵥ x) i)^2 := by
    have hi (i) : w i < 1 :=
      (single_le_sum (f := w) (fun j _ => (hw j).le) (mem_univ i)).trans_lt ht
    have hne : A *ᵥ x ≠ 0 := fun h => hx (ha (h.trans (A.mulVec_zero).symm))
    obtain ⟨i,hz⟩ := Function.ne_iff.mp hne
    exact sum_lt_sum (fun j _ => mul_le_of_le_one_left (sq_nonneg _) (hi j).le)
      ⟨i,mem_univ _,mul_lt_of_lt_one_left (sq_pos_of_ne_zero hz) (hi i)⟩
  exact hu.not_ge (sub_nonpos.mp hg)

theorem compress_threshold (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (ht : ∑ i, w i < 1) (hb : Obstructed A w) :
    ∃ (n : ℕ) (B : Frame n r) (v : Fin n → ℝ), r < n ∧ n ≤ r*(r+1)/2 ∧
      Function.Injective B.mulVec ∧ LinearIndependent ℝ (moment B) ∧
      (∀ j, 0 < v j) ∧ Obstructed B v ∧ (∑ j, v j) ≤ ∑ i, w i := by
  classical
  obtain ⟨S,u,_,hp,hs,he,hl⟩ := independent_support (moment A) univ w (fun i _ => hw i)
  let e := (Fintype.equivFin ↥S).symm
  let C := cut A S
  let B := C.submatrix e id
  let v := fun j => u (e j).val
  have hi := cut_injective ha hw he
  have hi' : Function.Injective B.mulVec := by
    intro x y h
    apply hi
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun h j
  have hlin : LinearIndependent ℝ (moment C) := hl
  have hlin' : LinearIndependent ℝ (moment B) := hlin.comp e e.injective
  have hp' (j) : 0 < v j := hp _ (e j).property
  have hsum : (∑ j, v j) ≤ ∑ i, w i := by
    have hu : (∑ j, v j) = ∑ i : S, u i.val :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    exact hu.trans_le ((sum_attach S u).trans_le hs)
  have hb' : Obstructed B v := by
    intro T ht'
    obtain ⟨x,hx,hg⟩ := cut_obstructed he hb (T.map e.toEmbedding) ((card_map _).trans ht')
    have hc : cost B v x = cost C (fun j => u j.val) x :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    refine ⟨x,hx,?_⟩
    rw [gap,hc]
    rw [gap,sum_map] at hg
    exact hg
  have hlo := obstructed_rank hi' hp' (hsum.trans_lt ht) hb'
  have hhi := (support_card hi' hlin').2
  rw [Fintype.card_fin] at hlo hhi
  exact ⟨_,B,v,hlo,hhi,hi',hlin',hp',hb',hsum⟩

theorem costs_below (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    (ht : ∑ i, w i < 1) (hb : Obstructed A w) :
    ∃ u ∈ costs r, u ≤ ∑ i, w i := by
  obtain ⟨m,B,v,_,hm,hB,_,hv,hl,hs⟩ := compress_threshold ha hw ht hb
  obtain ⟨U,hU,hu⟩ := make_frame hB hv hl
  refine ⟨∑ i, v i, Set.mem_iUnion.mpr ⟨⟨m,Nat.lt_succ_of_le hm⟩,?_⟩,hs⟩
  refine ⟨(U,v),⟨⟨hU,?_⟩,?_⟩,rfl⟩
  · intro i
    exact ⟨(hv i).le,(single_le_sum (f := v) (fun j _ => (hv j).le)
      (mem_univ i)).trans (hs.trans ht.le)⟩
  intro S hS
  obtain ⟨x,y,hx,hy,he⟩ := hu S hS
  rw [isometry_sq hU] at hx
  exact ⟨x,y,hx,hy,he⟩

theorem threshold_of_cost (hc : t ∈ costs r) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧ Threshold k t := by
  obtain ⟨n,⟨U,w⟩,⟨⟨hU,hw⟩,hb⟩,rfl⟩ := Set.mem_iUnion.mp hc
  change Uᵀ * U = 1 at hU
  have hi : Function.Injective U.mulVec := by
    intro x y he
    simpa only [mulVec_mulVec,hU,one_mulVec] using congrArg Uᵀ.mulVec he
  refine boundary_drop hi (fun i => (hw i).1) (w := w) ?_
  intro S hs
  obtain ⟨x,y,hx,hy,he⟩ := hb S hs
  exact ⟨x,y,(isometry_sq hU x).trans hx,hy,he⟩

end RA18.Weight
