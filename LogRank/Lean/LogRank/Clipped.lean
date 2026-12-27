module

public import LogRank.TubeCriterion
public import LogRank.LinearApprox

/-! Clipping the squared error at one permits arbitrary outliers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank
open Finset

variable {X Y : Type} {b q r : ℕ}

def clippedLoss (u v : ℝ) : ℝ := min 1 ((u-v)^2)

theorem clippedLoss_nonneg (u v : ℝ) : 0 ≤ clippedLoss u v :=
  le_min zero_le_one (sq_nonneg _)

private theorem unclip {s : Finset Y} {u v : Y → ℝ}
    (h : ∑ j ∈ s, clippedLoss (u j) (v j) ≤ 1/16) :
    ∑ j ∈ s, (u j - v j)^2 ≤ 1/16 := by
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) h
  have h1 := (Finset.single_le_sum (s := s)
    (f := fun i => clippedLoss (u i) (v i))
    (fun _ _ => clippedLoss_nonneg _ _) hj).trans h
  unfold clippedLoss at h1 ⊢
  have hx : (u j - v j)^2 ≤ (1:ℝ) := by
    rcases min_le_iff.mp h1 with hbad | hgood <;> linarith
  exact le_min hx le_rfl

theorem clipped_tube [Fintype X] (M L : Matrix X (Fin r) ℝ)
    (hm : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hb : 0 < b) (hr : L.rank ≤ q)
    (he : ∀ x, ∑ i, clippedLoss (M x i) (L x i) ≤ (b:ℝ)) :
    ∃ U : Finset X, Fintype.card X ≤ 2^(256*b)*U.card ∧
      (M.submatrix (Subtype.val : ↥U → X) id).rank ≤ tubeBound r q b := by
  let E := Matrix.of fun x i => Real.sqrt (clippedLoss (M x i) (L x i))
  have e2 (x i) : (E x i)^2 = clippedLoss (M x i) (L x i) :=
    Real.sq_sqrt (clippedLoss_nonneg _ _)
  apply tube_partition (p := q*(height r+4)/3) M E hb (fun x => by simp only [e2]; exact he x)
  intro U J hj
  let u := (Subtype.val : ↥U → X)
  let j := (Subtype.val : ↥J → Fin r)
  have hY : Fintype.card ↥J ≤ r := by
    rw [Fintype.card_coe]
    exact J.card_le_univ.trans_eq (Fintype.card_fin _)
  have hl := (L.rank_submatrix_le u j).trans hr
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 3), mul_comm]
  apply small_tube_rank hY (fun x i => hm (u x) (j i)) hl
  intro x
  have hk := hj x.val x.property
  simp only [e2] at hk
  have ha := unclip (u := M x.val) (v := L x.val) hk
  rw [← Finset.sum_attach J] at ha
  exact ha


/-- A weighted half-set lemma, with nonnegative real weights. -/
theorem light_half [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {C : ℝ} (hc : 0 < C)
    (h : 2 * ∑ x, w x ≤ Fintype.card X * C) :
    ∃ U : Finset X, Fintype.card X ≤ 2*U.card ∧ ∀ x ∈ U, w x ≤ C := by
  classical
  let p (x : X) := w x ≤ C
  let U := univ.filter p
  let B := univ.filter fun x => ¬ p x
  refine ⟨U,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have he : U.card + B.card = Fintype.card X :=
    (card_filter_add_card_filter_not p).trans card_univ
  have hl : (B.card:ℝ)*C ≤ ∑ x, w x := by
    calc
      _ = ∑ _x ∈ B, C := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ B, w x := sum_le_sum fun x hx =>
        (lt_of_not_ge (mem_filter.mp hx).2).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hw x
  have hb : 2 * B.card ≤ Fintype.card X := by
    have ht : 2*(B.card:ℝ) ≤ Fintype.card X := by
      apply le_of_mul_le_mul_right _ hc
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hl zero_le_two).trans h
    exact_mod_cast ht
  omega

variable [Fintype X] [Fintype Y]

/-- Average clipped energy on the whole table yields a spanning list of
actual columns with bounded total clipped energy on each retained row. -/
theorem clipped_basis (M L : Matrix X Y ℝ)
    (hb : 0 < b) (hr : 0 < r) (hM : M.rank ≤ r)
    (he : 4*(r:ℝ) * (∑ x, ∑ y, clippedLoss (M x y) (L x y)) ≤
      b * (Fintype.card X : ℝ) * Fintype.card Y) [Nonempty X] :
    ∃ (V : Finset Y) (e : ℕ) (c : Fin e → ↥V) (U : Finset X),
      Fintype.card Y ≤ 2 * V.card ∧ e ≤ r ∧ Fintype.card X ≤ 2 * U.card ∧
      let N := M.submatrix id (Subtype.val : ↥V → Y)
      Submodule.span ℝ (Set.range (N.col ∘ c)) = Submodule.span ℝ (Set.range N.col) ∧
      ∀ x ∈ U, ∑ i, clippedLoss (M x (c i).val) (L x (c i).val) ≤ (b:ℝ) := by
  let E (x : X) (y : Y) := clippedLoss (M x y) (L x y)
  have hn (x y) : 0 ≤ E x y := clippedLoss_nonneg _ _
  have hx : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨V,hV,hw⟩ := light_half (fun y => 2*(r:ℝ)*∑ x, E x y)
    (fun y => mul_nonneg (by positivity) (sum_nonneg fun x _ => hn x y))
    (show 0 < (b:ℝ) * Fintype.card X by positivity) (by
      rw [← mul_sum,sum_comm]
      convert he using 1 <;> (try dsimp [E]) <;> ring)
  let N := M.submatrix id (Subtype.val : ↥V → Y)
  obtain ⟨c,_,hc⟩ := code_columns N
  have he' : N.rank ≤ r := (Matrix.rank_submatrix_le _ _ _).trans hM
  have htot : 2 * ∑ x, ∑ i, E x (c i).val ≤ Fintype.card X * (b:ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
    rw [sum_comm,← mul_assoc,mul_comm (r:ℝ) 2,mul_sum]
    calc
      _ ≤ ∑ _i : Fin N.rank, (b:ℝ)*Fintype.card X :=
        sum_le_sum fun i _ => hw _ (c i).property
      _ = (N.rank:ℝ) * (b* (Fintype.card X:ℝ)) := by
        rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      _ ≤ _ := by
        rw [mul_comm (b:ℝ)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast he') (by positivity)
  obtain ⟨U,hU,hu⟩ := light_half (fun x => ∑ i, E x (c i).val)
    (fun x => sum_nonneg fun i _ => hn x (c i).val) (by positivity) htot
  exact ⟨V,N.rank,c,U,hV,he',hU,hc,hu⟩

theorem tubeBound_mono {e : ℕ} (he : e ≤ r) :
    tubeBound e q b ≤ tubeBound r q b := by
  unfold tubeBound
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.div_le_div_right
      (Nat.mul_le_mul_left q (Nat.add_le_add_right (height_mono he) 4))))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right he) 1))

/-- Approximation with clipped mean square error at most b/(4r) yields
an exact low-rank submatrix on a fraction of at least 2^(-256b-2). -/
theorem clipped_block (M L : Matrix X Y ℝ)
    (hm : ∀ x y, M x y = 0 ∨ M x y = 1)
    (hb : 0 < b) (hr : 0 < r) (hM : M.rank ≤ r)
    (he : 4*(r:ℝ) * (∑ x, ∑ y, clippedLoss (M x y) (L x y)) ≤
      b * (Fintype.card X : ℝ) * Fintype.card Y) [Nonempty X] :
    ∃ (A : Finset X) (V : Finset Y),
      Fintype.card X * Fintype.card Y ≤ A.card * V.card * 2^(256*b+2) ∧
      (M.submatrix (Subtype.val : ↥A → X) (Subtype.val : ↥V → Y)).rank ≤
        tubeBound r L.rank b := by
  obtain ⟨V,e,c,U,hV,he',hU,hc,hu⟩ := clipped_basis M L hb hr hM he
  let u := (Subtype.val : ↥U → X)
  let v := (Subtype.val : ↥V → Y)
  let j : Fin e → Y := v ∘ c
  obtain ⟨A,ha,ht⟩ := clipped_tube (M.submatrix u j) (L.submatrix u j)
    (fun x i => hm (u x) (j i)) hb (L.rank_submatrix_le _ _)
    (fun x => hu _ x.property)
  refine ⟨ambient A,V,?_,?_⟩
  · rw [stable_ambient_card]
    rw [Fintype.card_coe] at ha
    apply le_trans (Nat.mul_le_mul (hU.trans (Nat.mul_le_mul_left _ ha)) hV)
    rw [pow_add 2 (256*b)]
    exact Nat.le_of_eq (by ring)
  · let N := M.submatrix id v
    let a := (Subtype.val : ↥(ambient A) → X)
    let l (x : ↥(ambient A)) : ↥A :=
      ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
    have h (x : ↥(ambient A)) : (l x).val.val = x.val :=
      (mem_ambient.mp x.property).choose_spec.2
    change (N.submatrix a id).rank ≤ _
    rw [Energy.basis_rank N c hc a]
    let D := (M.submatrix u j).submatrix (Subtype.val : ↥A → ↥U) id
    have eq : D.submatrix l id = N.submatrix a c := by
      ext x i
      simp only [D,N,u,j,a,Function.comp_apply,Matrix.submatrix_apply,id_eq,h]
    rw [← eq]
    exact (D.rank_submatrix_le _ _).trans (ht.trans (tubeBound_mono he'))

variable {a d h : ℕ} {f : X → Y → Bool}

/-- A stable obstruction is quantitatively rigid on every sufficiently
large rectangle, even for truncated loss and completely unrestricted
real-valued fits. Here r always refers to the ambient table. -/
theorem Stable.clipped_barrier (hs : Stable f d a)
    (hr : (bitMatrix f).rank = r) (hr' : 2 ≤ r)
    (hb : 0 < b) (ha : 2*(h+256*b+3) ≤ a)
    (S : Finset X) (T : Finset Y)
    (hv : Fintype.card X * Fintype.card Y ≤ S.card*T.card*2^h)
    (L : Matrix ↥S ↥T ℝ) (hc : tubeBound r L.rank b ≤ r/2) :
    (b:ℝ)*S.card*T.card <
      4*(r:ℝ) * (∑ x : ↥S, ∑ y : ↥T, clippedLoss (bitMatrix f x.val y.val) (L x y)) := by
  let _ := hs.left
  let _ := hs.right
  have hst := (Nat.mul_pos Fintype.card_pos Fintype.card_pos).trans_le hv
  have hS : 0 < S.card := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hst)
  let _ : Nonempty ↥S := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hS)
  by_contra! he
  let M := (bitMatrix f).submatrix (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)
  obtain ⟨A,B,hA,hB⟩ := clipped_block M L (fun x y => RealMenu.binary f _ _) hb
    (show 0 < r by omega) ((Matrix.rank_submatrix_le _ _ _).trans_eq hr)
    (by rw [Fintype.card_coe,Fintype.card_coe]; exact he)
  rw [Fintype.card_coe,Fintype.card_coe] at hA
  have hv' : Fintype.card X * Fintype.card Y ≤
      2^(h+256*b+2) * ((ambient A).card * (ambient B).card) := by
    rw [stable_ambient_card,stable_ambient_card]
    apply le_trans hv
    apply le_trans (Nat.mul_le_mul_right _ hA)
    rw [Nat.add_assoc h, pow_add 2 h]
    exact Nat.le_of_eq (by ac_rfl)
  have hr'' := Sparse.stable_rank_barrier hs (ambient A) (ambient B)
    (show 0 < r/2 by omega) (show 0 < 2 by decide) (by omega) ha hv'
  exact hr''.not_ge ((Sparse.ambient_rank (bitMatrix f) A B).trans (hB.trans hc))

end LogRank
