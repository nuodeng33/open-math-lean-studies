module

public import LogRank.ExceptionalCriterion

/-!
Extend a chosen set of rows without changing its lower size bound.
The added coordinates restore the original rank and create a whole
space of multipliers whose products cost zero modulo the columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exceptional
open ProductGrowth Relations Finset Matrix Module

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {H : ℕ}

theorem information_set (U : Space X) :
    ∃ n ≤ dim U, ∃ c : Fin n → X,
      (∀ w ∈ U, (∀ i, w (c i) = 0) → w = 0) ∧
      (∀ v : Fin n → ℝ, ∃ w ∈ U, ∀ i, w (c i) = v i) := by
  obtain ⟨n,hn,c,hc⟩ := detect U univ
    (fun w hw => Subtype.ext (funext fun x => hw x (mem_univ _)))
  let a := fun i => (c i).val
  let L := (LinearMap.funLeft ℝ ℝ a).domRestrict U
  have hi : Function.Injective L := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hc
    exact fun i => sub_eq_zero.mpr (congrFun huv i)
  have he : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,Fintype.card_fin,LinearMap.finrank_range_of_inj hi]
    exact le_antisymm (by
      have h := LinearMap.finrank_le_finrank_of_injective (f := L) hi
      rw [finrank_pi,Fintype.card_fin] at h
      exact h) hn
  refine ⟨n,hn,a,fun w hw hh => congrArg Subtype.val (hc ⟨w,hw⟩ hh),fun v => ?_⟩
  have hv : v ∈ LinearMap.range L := by rw [he]; trivial
  obtain ⟨w,hw⟩ := hv
  exact ⟨w.val,w.property,congrFun hw⟩

omit [Fintype X] in
theorem pull_exact {T : Type} (l : T → X) (V : Space X)
    (hv : ∀ w ∈ V, (∀ x, w (l x) = 0) → w = 0) :
    dim (pull l V) = dim V := by
  let L := ((pullAlg l).toLinearMap).domRestrict V
  have hi : Function.Injective L := by
    intro u v huv
    apply Subtype.ext
    exact sub_eq_zero.mp (hv _ (V.sub_mem u.property v.property)
      (fun x => sub_eq_zero.mpr (congrFun huv x)))
  have he := LinearMap.finrank_range_of_inj hi
  unfold L at he
  rwa [LinearMap.range_domRestrict] at he

def vanishing (V : Space X) (A : Finset X) :=
  V ⊓ LinearMap.ker (LinearMap.funLeft ℝ ℝ (Subtype.val : ↥A → X))

omit [Fintype Y] in
theorem vanish_dim (f : X → Y → Bool) (A : Finset X) :
    (bitMatrix (strip f A)).rank + dim (vanishing (columns f) A) = (bitMatrix f).rank :=
  rank_restrict_rows (bitMatrix f) (Subtype.val : ↥A → X)

/-- The extra rows can be chosen so that the kernel of restriction
to A is closed under all multipliers from V on the enlarged set. -/
theorem pad (V : Space X) (A : Finset X) :
    ∃ F : Finset X, A ⊆ F ∧
      let l : ↥F → X := Subtype.val
      dim (pull l V) = dim V ∧
      ∃ Z ≤ pull l V, dim Z = dim (vanishing V A) ∧ pull l V * Z ≤ Z := by
  classical
  let K := vanishing V A
  obtain ⟨n,_,c,hc,hfull⟩ := information_set K
  let F := A ∪ univ.image c
  let l : ↥F → X := Subtype.val
  have hd (w : X → ℝ) (hw : w ∈ V) (hz : ∀ x : ↥F, w (l x) = 0) : w = 0 := by
    apply hc w
    · refine ⟨hw,LinearMap.mem_ker.mpr ?_⟩
      exact funext fun x => hz ⟨x.val,mem_union_left _ x.property⟩
    exact fun i => hz ⟨c i,mem_union_right _ (mem_image_of_mem c (mem_univ _))⟩
  refine ⟨F,subset_union_left,pull_exact l V hd,pull l K,
    pull_le inf_le_left,pull_exact l K (fun w hw => hd w hw.1),?_⟩
  apply Submodule.mul_le.mpr
  rintro _ ⟨u,_,rfl⟩ _ ⟨w,hw,rfl⟩
  obtain ⟨z,hz,hval⟩ := hfull fun i => u (c i) * w (c i)
  refine ⟨z,hz,?_⟩
  funext x
  change z x.val = u x.val * w x.val
  rcases mem_union.mp x.property with hx|hx
  · have hz' : z x.val = 0 := congrFun (LinearMap.mem_ker.mp hz.2) ⟨x.val,hx⟩
    have hw' : w x.val = 0 := congrFun (LinearMap.mem_ker.mp hw.2) ⟨x.val,hx⟩
    rw [hw',hz',mul_zero]
  obtain ⟨i,_,hi⟩ := mem_image.mp hx
  rw [← hi]
  exact hval i

theorem no_outside {V Z : Space X} (hz : Z ≤ V) (hm : V*Z ≤ V)
    (hd : dim V ≤ H * dim Z) (hp : 1 ≤ H) : ¬ Outside V 1 H := by
  classical
  rintro ⟨B,_,hs,he⟩
  have hn : ¬ Z ≤ B :=
    fun h => hs.not_ge (hd.trans (Nat.mul_le_mul_left _ (ProductGrowth.mono h)))
  obtain ⟨w,hw,hh⟩ := Set.not_subset.mp (show ¬ (Z : Set (X → ℝ)) ⊆ B from hn)
  have hw' : w ≠ 0 := fun h => hh (h.symm ▸ B.zero_mem)
  let U := Submodule.span ℝ {w}
  have hu : U ≤ Z := (Submodule.span_singleton_le_iff_mem _ _).mpr hw
  have h₁ : dim U = 1 := finrank_span_singleton hw'
  have hdis : B ⊓ U = ⊥ := ((Submodule.disjoint_span_singleton' hw').mpr hh).eq_bot
  have h' := he U (hu.trans hz) (by omega) hdis (Encoded.of_dim (by omega))
  have hv : V*U ≤ overhead V 1 := by
    rw [overhead,mul_one]
    exact ((prod_le le_rfl hu).trans hm).trans le_sup_left
  rw [extra,sup_eq_left.mpr hv,Nat.sub_self,mul_zero,zero_add] at h'
  exact h'.not_ge (Nat.le_mul_of_pos_left _ hp)

omit [Fintype Y] in
theorem pad_thin {A : Finset X} (ht : Thin f (((bitMatrix f).rank+1)/2) A)
    (hr : 2 ≤ (bitMatrix f).rank) (hh : 3 ≤ H) :
    ∃ F : Finset X, A ⊆ F ∧ (bitMatrix (strip f F)).rank = (bitMatrix f).rank ∧
      ¬ Outside (columns (strip f F)) 1 H := by
  obtain ⟨F,hF,hv,Z,hz,hd,hm⟩ := pad (columns f) A
  have he : pull (Subtype.val : ↥F → X) (columns f) = columns (strip f F) :=
    pull_columns _ _
  change dim (pull (Subtype.val : ↥F → X) (columns f)) = _ at hv
  have hx : dim (columns f) ≤ H * dim Z := by
    have hn := vanish_dim f A
    unfold Thin at ht
    rw [dim_columns,hd]
    exact le_trans (by omega) (Nat.mul_le_mul_right _ hh)
  refine ⟨F,hF,?_,?_⟩
  · rw [he,dim_columns,dim_columns] at hv
    exact hv
  rw [← he]
  exact no_outside hz (hm.trans hz) (hv.trans_le hx) (by omega)

end LogRank.Exceptional
