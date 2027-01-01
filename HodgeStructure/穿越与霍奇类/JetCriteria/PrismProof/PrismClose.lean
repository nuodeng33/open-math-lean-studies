import PrismPath

noncomputable section
namespace Prism
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder I]
variable (g : I → V ≃ₗ[K] V)

omit [LinearOrder I] in
theorem path_sub (u v : I → V) (x y : V) (l : List I) :
    follow g (u-v) (x-y) l = follow g u x l - follow g v y l := by
  simp only [sub_eq_add_neg,followed_add,followed_neg]

omit [LinearOrder I] in
theorem choose_step [NeZero (2 : K)] (i : I) (x y : V)
    (h : x-y ∈ level g i) : ∃ a ∈ level g i, a+a = x-y := by
  refine ⟨(2 : K)⁻¹ • (x-y),Submodule.smul_mem _ _ h,?_⟩
  rw [← two_smul K,smul_smul,mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0),one_smul]

variable [NeZero (2 : K)]

theorem close_suffix {l : List I} (hl : l.Pairwise (· < ·))
    {v : I → V} {x : V}
    (hlev : ∀ i, v i ∈ level g i)
    (hpast : ∀ j, j ∉ l → (∀ i ∈ l, j < i) ∧ v j = g j x - x)
    (hend : follow g v x l = -x) : v ∈ chord g := by
  induction l generalizing x v with
  | nil =>
    have hx : x = 0 := by
      have h : x+x = 0 := eq_neg_iff_add_eq_zero.mp hend
      rw [← two_smul K] at h
      simpa [smul_smul,two_ne_zero] using congrArg (fun v : V => (2 : K)⁻¹ • v) h
    have hv : v = 0 := by
      funext j
      simpa [hx] using (hpast j (by simp)).2
    rw [hv]
    exact Submodule.zero_mem _
  | cons i l ih =>
    obtain ⟨hli,hl'⟩ := List.pairwise_cons.mp hl
    let y := (g i).symm (x + v i)
    have hy : g i y = x + v i := LinearEquiv.apply_symm_apply _ _
    have hh : x-y ∈ level g i := by
      have ez : x-y = (g i y-y)-v i := by rw [hy]; abel
      rw [ez]
      exact Submodule.sub_mem _ (level_mem g i y) (hlev i)
    obtain ⟨a,ha,e⟩ := choose_step g i x y hh
    have ey : x-a-a = y := by rw [sub_sub,e,sub_sub_cancel]
    have hz : v - row g i a ∈ chord g := by
      apply ih hl' (x := x-a)
      · exact fun j => Submodule.sub_mem _ (hlev j) (row_mem g i ha j)
      · intro j hj
        rw [Pi.sub_apply]
        by_cases hji : j = i
        · subst j
          refine ⟨hli,?_⟩
          have hv : v i = g i (x-a-a) - x := by rw [ey,hy]; abel
          simp only [hv,row,ite_true,map_sub]
          abel
        · obtain ⟨hji',hv⟩ := hpast j (by simp [hji,hj])
          have hjlt := hji' i List.mem_cons_self
          refine ⟨fun k hk => hji' k (List.mem_cons_of_mem i hk),?_⟩
          simp only [hv,row,hjlt.ne',not_lt_of_ge hjlt.le,ite_false,map_sub]
          abel
      · rw [follow] at hend
        have ee : x-a = y - (-a) := by rw [← ey]; abel
        rw [ee,path_sub,follow_tail g i a hli]
        change follow g v y l = -x at hend
        rw [hend,← ey]
        abel
    simpa using (chord g).add_mem hz (in_chord g i ha)

theorem parabolic {l : List I} (hl : l.Pairwise (· < ·)) (hI : ∀ i, i ∈ l)
    (v : I → V) :
    v ∈ chord g ↔ (∀ i, v i ∈ level g i) ∧ closes g l v := by
  constructor
  · intro h
    exact ⟨chord_levels g h,chord_closes g hl hI h⟩
  · rintro ⟨h,x,hx⟩
    exact close_suffix g hl h (fun j hj => False.elim (hj (hI j))) hx

end Prism
