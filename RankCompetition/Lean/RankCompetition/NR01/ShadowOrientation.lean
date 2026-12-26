module

public import RankCompetition.NR01.ShadowOrder
public import RankCompetition.NR01.ShadowTables
public import RankCompetition.NR01.ShadowMetric

/-!
# Projection order, distances, and incidence of transverse lines
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}

include F in
theorem improve {S : Finset I} (_hx : S ⊆ active x.val) (hy : S ⊆ active y.val)
    (f : (I → ℝ) →ₗ[ℝ] ℝ) (h : f x.val < f y.val) :
    ∃ k ∈ active x.val, k ∉ S ∧ f x.val < f (F.next x k).val := by
  obtain ⟨D,hd⟩ := directions_of_basis F.full.simple
  have hp : 0 < f (y.val - x.val) := by rw [map_sub]; exact sub_pos.mpr h
  rw [hd.decompose,map_sum] at hp
  have hex : ∃ k ∈ active x.val, 0 < f (y.val k • D x k) := by
    by_contra! hh
    exact hp.not_ge (sum_nonpos hh)
  obtain ⟨k,hk,hf⟩ := hex
  rw [map_smul,smul_eq_mul] at hf
  have hkS : k ∉ S := by
    intro hs
    rw [mem_active.mp (hy hs),zero_mul] at hf
    exact lt_irrefl _ hf
  obtain ⟨v,t,ht,he,hv,hkeep,_⟩ := hd.pivot F.ray x hk
  refine ⟨k,hk,hkS,?_⟩
  rw [F.unique hk hv hkeep,he,map_add,map_smul,smul_eq_mul]
  exact lt_add_of_pos_right _ (mul_pos ht (pos_of_mul_pos_right hf (y.property.1.2 k)))

include F in
theorem no_split {S : Finset I} (hs : S.card = 3) (hx : S ⊆ active x.val)
    (hy : S ⊆ active y.val) (hl : Linked x y)
    (f : (I → ℝ) →ₗ[ℝ] ℝ) (he : f x.val = f y.val)
    {u v : Points W b} (hu : S ⊆ active u.val) (hv : S ⊆ active v.val)
    (h1 : f x.val < f u.val) (h2 : f v.val < f x.val) : False := by
  obtain ⟨k,hk,hn,hp⟩ := F.improve hx hu f h1
  obtain ⟨l,hl',hn',hq⟩ := F.improve hx hv (-f) (neg_lt_neg h2)
  obtain ⟨r,hr,hry,hkeep⟩ := hl
  have hny : r ∉ S := fun h => hry (hy h)
  have heq := F.unique hr hry hkeep
  have hkr : k ≠ r := fun e => by rw [e,heq,he] at hp; exact lt_irrefl _ hp
  simp only [LinearMap.neg_apply,neg_lt_neg_iff] at hq
  have hlr : l ≠ r := fun e => by rw [e,heq,he] at hq; exact lt_irrefl _ hq
  have hkl : k ≠ l := fun e => hp.not_ge (e.symm ▸ hq.le)
  have hsub : ({k,l,r} : Finset I) ⊆ active x.val \ S :=
    insert_subset (mem_sdiff.mpr ⟨hk,hn⟩) (insert_subset (mem_sdiff.mpr ⟨hl',hn'⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hr,hny⟩)))
  have hc := card_le_card hsub
  rw [card_sdiff_of_subset hx,F.full.card,hs,
    show ({k,l,r} : Finset I).card = 3 from card_eq_three.mpr ⟨k,l,r,hkl,hkr,hlr,rfl⟩] at hc
  omega

end FiveSlice

namespace Wheel

variable (C : Wheel W b) (F : FiveSlice W b) {x y z w : Points W b}

include F in
theorem face_order {S : Finset I} (hs : S.card = 3) (hx : S ⊆ active x.val)
    (hy : S ⊆ active y.val) (hl : Linked x y)
    (hz : S ⊆ active z.val) (hw : S ⊆ active w.val)
    (h1 : C.index x < C.index z) (h2 : C.index z < C.index y) :
    C.index x ≤ C.index w ∧ C.index w ≤ C.index y := by
  obtain ⟨f,he,hi,ho⟩ := C.secant (lt_trans h1 h2)
  by_contra! h
  have h' : C.index w < C.index x ∨ C.index y < C.index w := by omega
  exact F.no_split hs hx hy hl f he hz hw (hi _ h1 h2) (ho _ h')

end Wheel

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : FiveSlice W b)
  {i j k l : I}

def Touches : Prop := ∃ i ∈ P.L, ∃ j ∈ P.L,
    M.proj (P.v j).val = Gon.spin n * M.proj (P.v i).val

theorem transverse_ne (hm : P.Marked M) (hi : i ∈ P.L) (hj : j ∈ P.L)
    (hk : k ∈ P.T) (hne : i ≠ j) :
    M.proj (F.next (P.v i) k).val ≠ M.proj (F.next (P.v j) k).val := by
  intro h
  have he := M.inj _ ((hm _ hi).2 _ (F.linked (P.trans_active hi hk))) _
    ((hm _ hj).2 _ (F.linked (P.trans_active hj hk))) h
  have hpos := P.next_pos F hi hk
  rw [he] at hpos
  have hik : i ≠ k := fun e => (mem_sdiff.mp hk).2 (e ▸ hi)
  exact hpos.ne' (mem_active.mp (F.keeps (P.trans_active hj hk)
    (mem_active.mpr (P.v_zero hj (P.subset hi) hne)) hik))

theorem offset_image (i k : I) :
    M.proj (P.offset F i k) = M.proj (F.next (P.v i) k).val -
      P.factor F i k • M.proj (P.v i).val := by
  rw [offset,map_sub,map_smul]

theorem expansion (hn : 3 ≤ n) (hm : P.Marked M) (hc : P.Touches M)
    (hi : i ∈ P.L) (hk : k ∈ P.T) : 1 ≤ P.factor F i k := by
  by_contra! h
  have contract (j : I) (hj : j ∈ P.L) : P.factor F j k < 1 := by
    obtain ⟨t,ht,_,he⟩ := P.proportional M F hi hj hk
    exact sub_pos.mp (he.symm ▸ mul_pos ht (sub_pos.mpr h))
  obtain ⟨a,ha,c,hc',he⟩ := hc
  have hp := M.root _ (hm _ ha).1
  have hq := M.root _ (hm _ hc').1
  have h0 : 0 < n := by omega
  have hd : Gon.score (M.proj (P.v c).val) (M.proj (P.v a).val) =
      Real.cos (2 * theta n) := by rw [he,Gon.side_score h0 hp]
  have ne : c ≠ a := by
    intro eq
    rw [eq,Gon.self_score h0 hp] at hd
    exact (Gon.step_lt hn).ne hd.symm
  obtain ⟨t,ht,h',h''⟩ := P.proportional M F ha hc' hk
  have hproj := congrArg M.proj h'
  rw [P.offset_image,map_smul,P.offset_image] at hproj
  have hx := M.root _ ((hm _ ha).2 _ (F.linked (P.trans_active ha hk)))
  have hy := M.root _ ((hm _ hc').2 _ (F.linked (P.trans_active hc' hk)))
  have heq := Gon.chord_relation h0 hp hq hx hy ht h'' hproj
  rw [hd] at heq
  have hu := Gon.chord_score hn hy hx (P.transverse_ne M F hm hc' ha hk ne)
  have hprod : P.factor F a k * P.factor F c k < 1 := by
    nlinarith [contract _ ha, contract _ hc', P.factor_pos F ha hk]
  linarith [mul_lt_mul_of_pos_right hprod (sub_pos.mpr (Gon.step_lt hn))]

include F in
theorem missing (hn : 3 ≤ n) (hm : P.Marked M) (hc : P.Touches M) (z : Points W b) :
    ¬P.L ⊆ active z.val := by
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) P.three)
  exact P.avoids_omission M F hi (fun _ hk => P.expansion M F hn hm hc hi hk) z

include F in
theorem exits_inward (hn : 3 ≤ n) (hc : Circular M) (hm : P.Marked M) (hu : P.Touches M)
    (hi : i ∈ P.L) (he : P.EndLabel M i) (hj : j ∈ P.L) :
    Gon.score (M.proj (P.v j).val) (Gon.spin n * M.proj (P.v i).val) <
      Gon.score (M.proj (P.v j).val) (M.proj (P.v i).val) := by
  obtain ⟨w,_,⟨k,hk,hkw,hkeep⟩,hproj⟩ := hc _ (hm _ hi).1
  have hw : F.next (P.v i) k = w := F.unique hk hkw hkeep
  rw [← hw] at hproj
  have hkt : k ∈ P.T := by
    have hku : k ∈ P.U := by
      rw [P.act i hi] at hk
      exact (mem_erase.mp hk).2
    apply mem_sdiff.mpr
    refine ⟨hku,?_⟩
    intro hl
    rw [P.same_simplex F hi hk hl] at hproj
    exact he k hl hproj
  obtain ⟨t,ht,hp,heq⟩ := P.proportional M F hi hj hkt
  have hpm := congrArg M.proj hp
  rw [P.offset_image,map_smul,P.offset_image,hproj] at hpm
  have hl := F.linked (P.trans_active hj hkt)
  have m1 := (hm _ hj).1
  have m2 := (hm _ hj).2 _ hl
  have hne := show M.proj (P.v j).val ≠ M.proj (F.next (P.v j) k).val from
    fun h => hl.ne (M.inj _ m1 _ m2 h)
  exact Gon.directed hn (M.root _ m1) (M.root _ (hm _ hi).1) (M.root _ m2) hne
    ht (P.expansion M F hn hm hu hj hkt) heq hpm

include F in
theorem tight_consecutive (hn : 41 ≤ n) (hc : Circular M) (hm : P.Marked M) (hu : P.Touches M) :
    P.Consecutive M := by
  have hle := card_le_card P.subset
  rw [P.big,F.full.dim] at hle
  have hsize : P.L.card < n := by omega
  have h0 : 0 < n := by omega
  intro f hf i hi j hj
  obtain ⟨l,hl,el,pl⟩ := P.end_label M hsize hm f hf hi
  obtain ⟨m,hm',em,pm⟩ := P.end_label M hsize hm f hf hj
  by_cases e : l = m
  · exact el.symm.trans ((congrArg f e).trans em)
  rcases Gon.choose_nearer h0 (M.root _ (hm _ hl).1) (M.root _ (hm _ hm').1)
      (P.projected_ne M hm hl hm' e) with h|h
  · exact ((P.exits_inward M F (by omega) hc hm hu hl pl hm').not_ge h).elim
  exact ((P.exits_inward M F (by omega) hc hm hu hm' pm hl).not_ge h).elim

open scoped ComplexConjugate

theorem pencil (hn : 0 < n) (hm : P.Marked M)
    (hi : i ∈ P.L) (hk : k ∈ P.T) (hj : j ∈ P.L) :
    M.proj (P.offset F i k) + conj (M.proj (P.offset F i k)) *
        (M.proj (P.v j).val * M.proj (F.next (P.v j) k).val) =
      ((1 - P.factor F i k : ℝ) : ℂ) *
        (M.proj (P.v j).val + M.proj (F.next (P.v j) k).val) := by
  obtain ⟨t,ht,hq,he⟩ := P.proportional M F hi hj hk
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne')
  let z := M.proj (P.offset F i k)
  let x := M.proj (P.v j).val
  let y := M.proj (F.next (P.v j) k).val
  have hx : x * conj x = 1 := Gon.unit_conj hn (M.root _ (hm _ hj).1)
  have hy : y * conj y = 1 := Gon.unit_conj hn (M.root _
    ((hm _ hj).2 _ (F.linked (P.trans_active hj hk))))
  have hproj : (t : ℂ) * z = y - (P.factor F j k : ℂ) * x := by
    have h := congrArg M.proj hq.symm
    rw [map_smul,P.offset_image M F j k,Complex.real_smul,Complex.real_smul] at h
    exact h
  have hc : (t : ℂ) * conj z = conj y - (P.factor F j k : ℂ) * conj x := by
    simpa only [map_mul,map_sub,Complex.conj_ofReal] using congrArg conj hproj
  have hcoef : (t : ℂ) * (↑(1 - P.factor F i k : ℝ) : ℂ) = 1 - (P.factor F j k : ℂ) := by
    exact_mod_cast he.symm
  change (t : ℂ) * (z + conj z * (x*y)) = (t : ℂ) * (↑(1 - P.factor F i k : ℝ) * (x+y))
  rw [mul_add,← mul_assoc _ (conj z),← mul_assoc _ _ (x+y),hproj,hc,hcoef]
  linear_combination x * hy - (P.factor F j k : ℂ) * y * hx

theorem transverse_det (hn : 0 < n) (hm : P.Marked M)
    (hi : i ∈ P.L) (hk : k ∈ P.T) (hj : j ∈ P.L) (hl : l ∈ P.L) :
    chordDet (M.proj (P.v i).val) (M.proj (F.next (P.v i) k).val)
      (M.proj (P.v j).val) (M.proj (F.next (P.v j) k).val)
      (M.proj (P.v l).val) (M.proj (F.next (P.v l) k).val) = 0 := by
  have hu := P.pencil M F hn hm hi hk hi
  have hv := P.pencil M F hn hm hi hk hj
  have hw := P.pencil M F hn hm hi hk hl
  let R : ℂ := ↑(1 - P.factor F i k : ℝ)
  let z := M.proj (P.offset F i k)
  let x := M.proj (P.v i).val * M.proj (F.next (P.v i) k).val
  let y := M.proj (P.v j).val * M.proj (F.next (P.v j) k).val
  let w := M.proj (P.v l).val * M.proj (F.next (P.v l) k).val
  let X := M.proj (P.v i).val + M.proj (F.next (P.v i) k).val
  let Y := M.proj (P.v j).val + M.proj (F.next (P.v j) k).val
  let Z := M.proj (P.v l).val + M.proj (F.next (P.v l) k).val
  change z + conj z * x = R * X at hu
  change z + conj z * y = R * Y at hv
  change z + conj z * w = R * Z at hw
  change (Y-X) * (w-x) - (Z-X) * (y-x) = 0
  by_cases h : R = 0
  · have h0 : P.factor F i k = 1 := by
      have e : 1 - P.factor F i k = 0 := Complex.ofReal_eq_zero.mp h
      exact (sub_eq_zero.mp e).symm
    have hz : z ≠ 0 := by
      intro he
      have hl' := F.linked (P.trans_active hi hk)
      unfold z at he
      rw [P.offset_image,h0,one_smul,sub_eq_zero] at he
      exact hl'.ne (M.inj _ (hm _ hi).1 _ ((hm _ hi).2 _ hl') he.symm)
    rw [h] at hu hv hw
    have eq1 : y = x := mul_left_cancel₀ ((map_ne_zero _).mpr hz)
      (by linear_combination hv - hu)
    have eq2 : w = x := mul_left_cancel₀ ((map_ne_zero _).mpr hz)
      (by linear_combination hw - hu)
    rw [eq1,eq2]
    ring
  apply mul_left_cancel₀ h
  linear_combination (w-y) * hu + (x-w) * hv + (y-x) * hw

end Packet

end RankCompetition.NR01.Odd.Slice
