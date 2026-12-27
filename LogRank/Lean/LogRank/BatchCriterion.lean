module

public import LogRank.BatchBasis
public import LogRank.LocalApprox
public import LogRank.RealMenuCriterion

/-! Relating batch selection to exact fixed menus and communication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank
open Finset MvPolynomial Matrix
variable {X Y : Type} {f : X → Y → Bool} {r h a d : ℕ}

theorem batch_of_thin [Fintype X] [Fintype Y] (U : Finset X)
    (hu : Fintype.card X ≤ 2^h*U.card) (ht : Thin f ((r+1)/2) U)
    (hr : (bitMatrix f).rank = r) : BatchFit f r h := by
  classical
  subst r
  let r := (bitMatrix f).rank
  obtain ⟨c,_,hc⟩ := code_columns (bitMatrix f)
  let M := (bitMatrix (strip f U)).transpose
  obtain ⟨s,_,he⟩ := code_columns M
  let P : Matrix (Fin r) (Fin M.rank) (MvPolynomial (Fin 0) ℝ) :=
    Matrix.of fun j i => C (M (c j) (s i))
  let g (x : X) (_ : Fin 1) := x
  have hi : Function.Injective g := fun x y e => congrFun e 0
  refine ⟨c,1,M.rank,0,0,fun _ => P,U.image g,hc,?_,by decide,?_,?_,?_,?_⟩
  · intro i j l
    simp [P]
  · rw [show M.rank = (bitMatrix (strip f U)).rank from rank_transpose _]
    exact ht
  · rw [pow_zero,pow_one]
    exact Nat.two_pow_pos _
  · rw [card_image_of_injective _ hi,pow_one,pow_one]
    exact hu
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  have hm : M.col ⟨x,hx⟩ ∈ Submodule.span ℝ (Set.range (M.col ∘ s)) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  refine ⟨fun _ => 0,fun _ => ⟨u,?_⟩⟩
  funext j
  rw [mulVec,dotProduct_comm]
  simpa only [Ridge.dictionary,Matrix.map_apply,P,Matrix.of_apply,MvPolynomial.eval_C,
    dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Matrix.col_apply]
    using! congrFun hu (c j)

theorem batch_of_menu [Fintype X] [Fintype Y] (hmenu :
    realMenuMin f (((bitMatrix f).rank+1)/2) (2^h) = 0) :
    BatchFit f (bitMatrix f).rank h ∨ BatchFit (Function.swap f) (bitMatrix f).rank h := by
  rcases (realMenuMin_zero_iff f _ (Nat.two_pow_pos _)).mp hmenu with h'|h'
  · obtain ⟨U,_,hc,ht⟩ := h'.extracts (Nat.two_pow_pos _) (thin_empty f _)
      (fun _ _ hsub he => he.subset hsub) univ
    rw [card_univ] at hc
    exact Or.inl (batch_of_thin U hc ht rfl)
  obtain ⟨U,_,hc,ht⟩ := h'.extracts (Nat.two_pow_pos _) (thin_empty _ _)
    (fun _ _ hsub he => he.subset hsub) univ
  rw [card_univ] at hc
  exact Or.inr (batch_of_thin U hc ht (swap_rank f))

theorem Stable.no_batch [Fintype X] [Fintype Y] (hs : Stable f d a)
    (hr : 2 ≤ (bitMatrix f).rank) (ha : 4*(2*h+3) ≤ a) :
    ¬ BatchFit f (bitMatrix f).rank h := by
  let _ := hs.left
  intro hw
  obtain ⟨U,hu,ht⟩ := hw.strip
  have hm : Fintype.card X * Fintype.card Y ≤ U.card*(univ : Finset Y).card*2^(2*h+2) := by
    rw [card_univ]
    exact (Nat.mul_le_mul_right _ hu).trans_eq (by ac_rfl)
  exact (hs.no_dense_shrink hr ha U univ hm).not_ge
    ((rank_pullInputs (strip f U) id (Subtype.val : ↥(univ : Finset Y) → Y)).trans ht)

/-- The size of a batch is chosen as part of the certificate. The
polynomial in H(r) is uniform over all tables and all ranks. -/
def PolyBatch : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool), 2 ≤ (bitMatrix f).rank →
    let r := (bitMatrix f).rank
    let h := A*height r^p
    BatchFit f r h ∨ BatchFit (Function.swap f) r h

theorem claim_iff_batch : Claim ↔ PolyBatch := by
  constructor
  · intro h
    obtain ⟨A,p,he⟩ := claim_iff_real_menu.mp h
    exact ⟨A,p,fun X Y _ _ _ _ f _ => batch_of_menu (he X Y f)⟩
  rintro ⟨A,p,h⟩
  apply (claim_iff_stable 0).mpr
  refine ⟨8*A+12,p,fun R X Y _ _ f hr hs => ?_⟩
  let _ := hs.left
  let _ := hs.right
  by_contra! hg
  have ha : 4*(2*(A*height (bitMatrix f).rank^p)+3) ≤ (8*A+12)*height R^p := by
    have hm := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono hr) p)
    have ht : 1 ≤ height R^p := one_le_pow₀ (height_pos R)
    rw [add_mul,mul_assoc 8]
    omega
  rcases h X Y f hg with hf|hf
  · exact hs.no_batch hg ha hf
  exact hs.swap.no_batch (by rw [swap_rank f]; exact hg) ha (by rw [swap_rank f]; exact hf)

end LogRank
