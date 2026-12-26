module

public import DropUnion.GrassmannianCore

/-! The degree flag of a monic polynomial frame. This is the polynomial
part of the common A and C chart readback, before transport to projectors. -/
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

def acFlagPoly (p : PrefixParams) (M Y : ℝ[X]) : Fin 8 → ℝ[X] :=
  ![1,X,S_poly,Q_poly,H_drop p,T_drop p,M,Y]

lemma acFlag_cap (s : Rank32.Shape) (p : PrefixParams) (M Y : ℝ[X])
    (hm : HasCap (wirePivotDeg s 6) M) (hy : HasCap 32 Y) (i : Fin 8) :
    HasCap (wirePivotDeg s i) (acFlagPoly p M Y i) := by
  fin_cases i
  · cases s <;> exact hasCap_one
  · cases s <;> exact hasCap_X
  · cases s <;> exact hasCap_S
  · cases s <;> exact hasCap_Q
  · cases s <;> exact hasCap_H p
  · cases s <;> exact hasCap_T p
  · exact hm
  · cases s <;> exact hy

lemma acFlag_top (s : Rank32.Shape) (p : PrefixParams) (M Y : ℝ[X])
    (hm : M.coeff (wirePivotDeg s 6) = 1) (hy : Y.coeff 32 = 1) (i : Fin 8) :
    (acFlagPoly p M Y i).coeff (wirePivotDeg s i) = 1 := by
  fin_cases i
  · cases s <;> change (1 : ℝ[X]).coeff 0 = 1 <;> simp
  · cases s <;> change (X : ℝ[X]).coeff 1 = 1 <;> simp
  · cases s <;> change S_poly.coeff 2 = 1 <;> simp [S_poly,coeff_X_pow]
  · cases s <;> change Q_poly.coeff 4 = 1 <;> simp [Q_poly,coeff_X_pow]
  · cases s <;> exact coeff_H_8 p
  · cases s <;> exact coeff_T_12 p
  · exact hm
  · cases s <;> exact hy

def acFlagLower (G : Fin 8 → ℝ[X]) (i : Fin 8) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ {x | ∃ j : Fin 8, j < i ∧ x = G j}

lemma acFlagLower_cap (G : Fin 8 → ℝ[X]) (i : Fin 8) (d : ℕ)
    (h : ∀ j < i, HasCap d (G j)) {x : ℝ[X]} (hx : x ∈ acFlagLower G i) :
    HasCap d x := by
  unfold acFlagLower at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j,hj,rfl⟩ := hx; exact h j hj
  | zero => exact hasCap_zero d
  | add x y _ _ hx hy => exact hasCap_add hx hy
  | smul a x _ hx => exact hasCap_smul a hx

lemma acFlagSpan_cap (G : Fin 8 → ℝ[X]) (d : ℕ)
    (h : ∀ j, HasCap d (G j)) {x : ℝ[X]} (hx : x ∈ Submodule.span ℝ (range G)) :
    HasCap d x := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨j,rfl⟩ := hx; exact h j
  | zero => exact hasCap_zero d
  | add x y _ _ hx hy => exact hasCap_add hx hy
  | smul a x _ hx => exact hasCap_smul a hx

/-- Monic, strictly increasing degree flags determine the next generator
modulo the preceding ones. This is the physical coefficient elimination. -/
lemma acFlag_diff (d : Fin 8 → ℕ) (hd : StrictMono d)
    (G H : Fin 8 → ℝ[X]) (gc : ∀ j, HasCap (d j) (G j))
    (hc : ∀ j, HasCap (d j) (H j))
    (gtop : ∀ j, (G j).coeff (d j) = 1)
    (htop : ∀ j, (H j).coeff (d j) = 1)
    (he : Submodule.span ℝ (range G) = Submodule.span ℝ (range H))
    (i : Fin 8) : G i-H i ∈ acFlagLower H i := by
  have hmem : G i ∈ Submodule.span ℝ (range H) := he ▸ Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨c,hh⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hzAux : ∀ n : ℕ, ∀ j : Fin 8, 7-j.val=n → i < j → c j=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j hj hij
      have hcoeff : (∑ k, c k • H k).coeff (d j) = (G i).coeff (d j) := congrArg (fun P : ℝ[X] => P.coeff (d j)) hh
      rw [coeff_sum_finset,Finset.sum_eq_single j] at hcoeff
      · rw [poly_coeff_smul,htop j,mul_one,gc i _ (hd hij)] at hcoeff
        exact hcoeff
      · intro k _ hkj
        rcases lt_trichotomy k j with hlt|heq|hgt
        · rw [poly_coeff_smul,hc k _ (hd hlt),mul_zero]
        · exact (hkj heq).elim
        · rw [poly_coeff_smul,ih (7-k.val) (by omega) k rfl (hij.trans hgt),zero_mul]
      · simp
  have hz : ∀ j, i < j → c j=0 := fun j hj=>hzAux _ j rfl hj
  have hci : c i=1 := by
    have hcoeff : (∑ k, c k • H k).coeff (d i) = (G i).coeff (d i) := congrArg (fun P : ℝ[X]=>P.coeff (d i)) hh
    rw [coeff_sum_finset,Finset.sum_eq_single i] at hcoeff
    · rwa [poly_coeff_smul,htop i,mul_one,gtop i] at hcoeff
    · intro k _ hki
      rcases lt_trichotomy k i with hlt|heq|hgt
      · rw [poly_coeff_smul,hc k _ (hd hlt),mul_zero]
      · exact (hki heq).elim
      · rw [poly_coeff_smul,hz k hgt,zero_mul]
    · simp
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),hci,one_smul] at hh
  rw [←hh,add_sub_cancel_right]
  apply Submodule.sum_mem
  intro j hj
  by_cases hjlt : j < i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hjlt,rfl⟩)
  · have hji : i < j := lt_of_le_of_ne (le_of_not_gt hjlt) (Ne.symm (Finset.mem_erase.mp hj).1)
    rw [hz j hji,zero_smul]
    exact Submodule.zero_mem _


lemma acFlagLower_cubic (p : PrefixParams) (M Y : ℝ[X]) {P : ℝ[X]}
    (h : P ∈ acFlagLower (acFlagPoly p M Y) 4) : P.coeff 3 = 0 := by
  unfold acFlagLower at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    have hs : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases hs with rfl|rfl|rfl|rfl
    · exact hasCap_one 3 (by decide)
    · exact hasCap_X 3 (by decide)
    · exact hasCap_S 3 (by decide)
    exact show Q_poly.coeff 3 = 0 by simp [Q_poly,coeff_X_pow]
  | zero => simp
  | add x y _ _ hx hy => rw [coeff_add,hx,hy,add_zero]
  | smul a x _ hx => rw [poly_coeff_smul,hx,mul_zero]

lemma acFlagLower_twelve (p : PrefixParams) (M Y : ℝ[X]) {P : ℝ[X]}
    (h : P ∈ acFlagLower (acFlagPoly p M Y) 5) (k : ℕ)
    (hk : k=10 ∨ k=9 ∨ k=6 ∨ k=5 ∨ k=3) :
    P.coeff k = (H_drop p).coeff k * P.coeff 8 := by
  unfold acFlagLower at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    have hs : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · change (1 : ℝ[X]).coeff k = _ * (1 : ℝ[X]).coeff 8
      rw [hasCap_one k (by omega),hasCap_one 8 (by decide),mul_zero]
    · change (X : ℝ[X]).coeff k = _ * (X : ℝ[X]).coeff 8
      rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [coeff_X]
    · change (X^2 : ℝ[X]).coeff k = _ * (X^2 : ℝ[X]).coeff 8
      rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [coeff_X_pow]
    · change (X^4 : ℝ[X]).coeff k = _ * (X^4 : ℝ[X]).coeff 8
      rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [coeff_X_pow]
    · change (H_drop p).coeff k = _ * (H_drop p).coeff 8
      rw [coeff_H_8,mul_one]
  | zero => simp
  | add x y _ _ hx hy => rw [coeff_add,coeff_add,hx,hy,mul_add]
  | smul a x _ hx => rw [poly_coeff_smul,poly_coeff_smul,hx,mul_left_comm]

lemma acFlag_initial_six (p : PrefixParams) (M Y : ℝ[X]) :
    acFlagLower (acFlagPoly p M Y) 6 ≤ V_sub p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  apply Submodule.subset_span
  have hs : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  exact ⟨5,rfl⟩

lemma acFlag_initial_seven (p : PrefixParams) (M M' Y : ℝ[X])
    (h : M-M' ∈ V_sub p) : acFlagLower (acFlagPoly p M' Y) 7 ≤
      V_sub p ⊔ Submodule.span ℝ ({M}:Set ℝ[X]) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  by_cases hl : j < 6
  · exact Submodule.mem_sup_left (acFlag_initial_six p M' Y
      (Submodule.subset_span ⟨j,hl,rfl⟩))
  have he : j=6 := by omega
  subst j
  change M' ∈ _
  let W := V_sub p ⊔ Submodule.span ℝ ({M}:Set ℝ[X])
  have hm : M ∈ W := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton M))
  simpa using W.sub_mem hm (Submodule.mem_sup_left h)

lemma acFlag_quartic_read (s : Rank32.Shape) (G : Fin 8 → ℝ[X])
    (h : ∀ j, HasCap (wirePivotDeg s j) (G j)) (t u : ℝ)
    (he : Q_poly.comp (X+C (-t)) - Q_poly.comp (X+C (-u)) ∈ acFlagLower G 3) :
    t = u := by
  have hmono := (wirePolyBasis35_triangular s 0).1
  have hsmall (j : Fin 8) (hj : j < 3) : HasCap 2 (G j) := by
    have hk : wirePivotDeg s 2 = 2 := by cases s <;> rfl
    exact hasCap_mono ((hmono.monotone (show j ≤ 2 by omega)).trans_eq hk) (h j)
  have e := acFlagLower_cap G 3 2 hsmall he 3 (by decide)
  simp only [Q_poly,pow_comp,X_comp,coeff_sub,coeff_X_add_C_pow] at e
  norm_num at e
  linarith only [e]

theorem acFlag_identify (s : Rank32.Shape) (p q : PrefixParams) (M M' Y Y' : ℝ[X])
    (hm:HasCap (wirePivotDeg s 6) M) (hm1:M.coeff (wirePivotDeg s 6)=1)
    (hm':HasCap (wirePivotDeg s 6) M') (hm1':M'.coeff (wirePivotDeg s 6)=1)
    (hy:HasCap 32 Y) (hy1:Y.coeff 32=1)
    (hy':HasCap 32 Y') (hy1':Y'.coeff 32=1)
    (he : Submodule.span ℝ (range (acFlagPoly p M Y)) =
      Submodule.span ℝ (range (acFlagPoly q M' Y'))) :
    p=q ∧ M-M'∈V_sub p ∧ Y-Y'∈V_sub p⊔Submodule.span ℝ ({M}:Set ℝ[X]) := by
  have hmono := (wirePolyBasis35_triangular s 0).1
  have hc := acFlag_cap s q M' Y' hm' hy'
  have hd := acFlag_diff (wirePivotDeg s) hmono _ _ (acFlag_cap s p M Y hm hy) hc
    (acFlag_top s p M Y hm1 hy1) (acFlag_top s q M' Y' hm1' hy1') he
  have ho : H_drop p-H_drop q ∈ acFlagLower (acFlagPoly q M' Y') 4 := hd 4
  have hsmall (j : Fin 8) (hj : j < 4) : HasCap 4 (acFlagPoly q M' Y' j) := by
    have hk : wirePivotDeg s 3 = 4 := by cases s <;> rfl
    exact hasCap_mono ((hmono.monotone (show j ≤ 3 by omega)).trans_eq hk) (hc j)
  have hcap := acFlagLower_cap _ 4 4 hsmall ho
  have h₆ := hcap 6 (by decide)
  have h₅ := hcap 5 (by decide)
  have h₃ := acFlagLower_cubic _ _ _ ho
  have ht : T_drop p-T_drop q ∈ acFlagLower (acFlagPoly q M' Y') 5 := hd 5
  have h₈ : (T_drop p-T_drop q).coeff 8 = 0 := by
    simp [T_drop,coeff_C_mul,coeff_X_pow]
  have ht' (k:ℕ) (hk:k=10 ∨ k=9 ∨ k=6 ∨ k=5 ∨ k=3) :
      (T_drop p-T_drop q).coeff k=0 := by
    rw [acFlagLower_twelve q M' Y' ht k hk,h₈,mul_zero]
  have t₁₀:=ht' 10 (by decide)
  have t₉:=ht' 9 (by decide)
  have t₆:=ht' 6 (by decide)
  have t₅:=ht' 5 (by decide)
  have t₃:=ht' 3 (by decide)
  have hpq:p=q := by
    simp [H_drop,T_drop,coeff_C_mul,coeff_X_pow,sub_eq_zero]
      at h₆ h₅ h₃ t₁₀ t₉ t₆ t₅ t₃
    cases p; cases q
    congr
  subst q
  have hl : M-M'∈V_sub p := acFlag_initial_six p M' Y' (hd 6)
  exact ⟨rfl,hl,acFlag_initial_seven p M M' Y' hl (hd 7)⟩

#print axioms acFlag_quartic_read
#print axioms acFlag_identify
end
end MultiplicationBudget.DropUnion
