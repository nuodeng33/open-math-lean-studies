module

public import RankCompetition.NR01.ShadowWalk

/-!
# Unchanged exchanges along edges avoiding all triangles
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

def Distinct (x : Points W b) : Prop :=
  Set.InjOn (F.add x) (↑(active x.val) : Set I)

theorem onto (hx : F.Distinct x) (hj : j ∉ active x.val) :
    ∃ i ∈ active x.val, F.add x i = j := by
  have eq : (active x.val).image (F.add x) = (active x.val)ᶜ := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      exact mem_compl.mpr (F.enters hk)
    · rw [card_image_of_injOn hx, card_compl, F.full.card, F.labels]
  exact mem_image.mp (eq.symm ▸ mem_compl.mpr hj : j ∈ (active x.val).image (F.add x))

private theorem descend (hi : i ∈ active x.val) (hj : j ∈ active x.val) (hji : j ≠ i)
    (hx : F.Distinct x) (hy : F.Distinct (F.next x i))
    (hne : F.add (F.next x i) j ≠ F.add x j) :
    (F.next x i).val (F.add (F.next x i) j) / x.val (F.add (F.next x i) j) <
    (F.next x i).val (F.add x j) / x.val (F.add x j) := by
  let y := F.next x i
  let u := F.next x j
  let v := F.next y j
  let a := F.add x i
  let c := F.add x j
  let d := F.add y j
  have hjy : j ∈ active y.val := F.keeps hi hj hji
  have hay : a ∈ active y.val := (F.star x).adds i hi
  have hax : a ∉ active x.val := F.enters hi
  have hdx : d ∉ active x.val := by
    intro h
    have hd : d = i := by
      by_contra h'
      exact F.enters hjy (F.keeps hi h h')
    exact hax ((hy hjy hay (hd.trans (F.back_add hi).symm)) ▸ hj)
  have hca : c ≠ a := fun e => hji (hx hj hi e)
  have hcy : c ∉ active y.val := F.off_next hi (F.enters hj) hca
  have huy : 0 < u.val j := pos_of_off (F.omits hj)
  have hvy : 0 < v.val j := pos_of_off (F.omits hjy)
  have hv : 0 < v.val i := pos_of_off (F.off_next hjy (F.omits hi) (by
    intro e
    apply hdx
    exact (show i = d from e) ▸ hi))
  have hyi : 0 < y.val i := pos_of_off (F.omits hi)
  let t := u.val j * v.val i / y.val i
  have ht : 0 < t := div_pos (mul_pos huy hv) hyi
  have eq : u.val j • (v.val - x.val) - v.val j • (u.val - x.val)
      - t • (y.val - x.val) = 0 := by
    refine x.property.2 _ (W.sub_mem (W.sub_mem
      (W.smul_mem _ (diff_mem v.property.1.1 x.property.1.1))
      (W.smul_mem _ (diff_mem u.property.1.1 x.property.1.1)))
      (W.smul_mem _ (diff_mem y.property.1.1 x.property.1.1))) ?_
    intro k hk
    by_cases hki : k = i
    · subst k
      have hu : u.val i = 0 := mem_active.mp (F.keeps hj hi hji.symm)
      simp [mem_active.mp hi,hu,t,hyi.ne']
    by_cases hkj : k = j
    · subst k
      simp [mem_active.mp hj,mem_active.mp hjy,mul_comm]
    have hky : k ∈ active y.val := F.keeps hi hk hki
    have hu : u.val k = 0 := mem_active.mp (F.keeps hj hk hkj)
    have hv' : v.val k = 0 := mem_active.mp (F.keeps hjy hky hkj)
    simp [mem_active.mp hk,mem_active.mp hky,hu,hv']
  have ec := congrFun eq c
  have ed := congrFun eq d
  have uc : u.val c = 0 := mem_active.mp ((F.star x).adds j hj)
  have vd : v.val d = 0 := mem_active.mp ((F.star y).adds j hjy)
  have vc : 0 < v.val c := pos_of_off (F.off_next hjy hcy hne.symm)
  have ud : 0 < u.val d := pos_of_off (F.off_next hj hdx hne)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,uc,vd] at ec ed
  have hc : 0 < x.val c := pos_of_off (F.enters hj)
  have hd : 0 < x.val d := pos_of_off hdx
  apply (div_lt_div_iff₀ hd hc).mpr
  apply lt_of_mul_lt_mul_left _ ht.le
  change t * (y.val d * x.val c) < t * (y.val c * x.val d)
  have e : t * (y.val c * x.val d) - t * (y.val d * x.val c) =
      u.val j * v.val c * x.val d + v.val j * u.val d * x.val c := by
    linear_combination -x.val d * ec + x.val c * ed
  exact sub_pos.mp (e.symm ▸ add_pos (mul_pos (mul_pos huy vc) hd) (mul_pos (mul_pos hvy ud) hc))

/-- Adjacent vertices with distinct incoming labels have the same paired
labels on all of their common coordinates. Otherwise a cyclic permutation
would strictly decrease the coordinate ratios. -/
theorem stable (hi : i ∈ active x.val) (hx : F.Distinct x)
    (hy : F.Distinct (F.next x i)) (hj : j ∈ active x.val) (hji : j ≠ i) :
    F.add (F.next x i) j = F.add x j := by
  let y := F.next x i
  let bad := ((active x.val).erase i).filter fun k => F.add y k ≠ F.add x k
  let cost (k : I) := y.val (F.add x k) / x.val (F.add x k)
  by_contra h
  obtain ⟨k,hk,hm⟩ := bad.exists_min_image cost
    ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨hji,hj⟩,h⟩⟩
  obtain ⟨hki,hkx⟩ := mem_erase.mp (mem_filter.mp hk).1
  have hky : k ∈ active y.val := F.keeps hi hkx hki
  have hka : k ≠ F.add x i := fun e => F.enters hi (e ▸ hkx)
  have hd : F.add y k ∉ active x.val := by
    intro hh
    by_cases e : F.add y k = i
    · exact hka (hy hky ((F.star x).adds i hi) (e.trans (F.back_add hi).symm))
    exact F.enters hky (F.keeps hi hh e)
  obtain ⟨l,hl,he⟩ := F.onto hx hd
  have hli : l ≠ i := by
    rintro rfl
    exact F.enters hky (he ▸ (F.star x).adds _ hi)
  have hly : l ∈ active y.val := F.keeps hi hl hli
  have ne : F.add y l ≠ F.add x l := by
    intro e
    have hlk : l = k := hy hly hky (e.trans he)
    exact (mem_filter.mp hk).2 (hlk ▸ he.symm)
  have hle := hm l (mem_filter.mpr ⟨mem_erase.mpr ⟨hli,hl⟩,ne⟩)
  unfold cost at hle
  rw [he] at hle
  exact (F.descend hi hkx hki hx hy (mem_filter.mp hk).2).not_ge hle

end FiveSlice

end RankCompetition.NR01.Odd.Slice
