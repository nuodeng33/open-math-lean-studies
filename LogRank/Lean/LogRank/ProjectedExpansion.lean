module

public import LogRank.MeasuredCost

/-!
Every sufficiently large subspace of the actual column space must
expand every nonzero low-degree seed on a sufficiently stable table.
The multiplier basis may consist of arbitrary real linear combinations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank

open ProductGrowth Measurement Finset Matrix Sparse

variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {U S : Space X} {H g K a m : ℕ}

theorem projection_library (hH : height (bitMatrix f).rank ≤ H)
    (hg : 0 < g) (hg' : g ≤ H) (hu : U ≤ columns f)
    (hsave : (bitMatrix f).rank + g ≤ g*dim U)
    (hp : 0 < dim S) (hs : dim S ≤ 2^(H^2)) (hk : K ≤ H) (hh : dim (U*S) ≤ K*dim S) :
    ∃ w ∈ S, w ≠ 0 ∧
      Library (Thin f (retain (2*g) (bitMatrix f).rank)) (supp w)
        (2^(price H + H)) := by
  obtain ⟨w,hw,hn,he⟩ := small_degree hH hg' hk hp hs hh
  obtain ⟨c,_,hc⟩ := code_columns (bitMatrix f)
  have h₁ : dim U + 1 ≤ 2^H :=
    (Nat.succ_le_succ ((ProductGrowth.mono hu).trans_eq (dim_columns _))).trans
      ((lt_two_height _).trans_le (Nat.pow_le_pow_right (by decide) hH))
  have hm := measured_menu (f := f) hg c hc hu le_sup_left le_sup_right hsave _ he
  refine ⟨w,hw,hn,hm.weaken (fun _ h => h) ?_⟩
  rw [Nat.add_comm (price H) H,pow_add]
  exact Nat.mul_le_mul_right _ h₁

theorem projection_menu (hH : height (bitMatrix f).rank ≤ H)
    (hg : 0 < g) (hg' : g ≤ H) (hu : U ≤ columns f)
    (hsave : (bitMatrix f).rank + g ≤ g*dim U)
    (hp : 0 < dim S) (hs : dim S ≤ 2^(H^2)) (hk : K ≤ H) (hh : dim (U*S) ≤ K*dim S) :
    ∃ w ∈ S, w ≠ 0 ∧
      realMenuError (strip f (supp w)) (retain (2*g) (bitMatrix f).rank)
        (2^(price H + H)) = 0 := by
  obtain ⟨w,hw,hn,hl⟩ := projection_library hH hg hg' hu hsave hp hs hk hh
  refine ⟨w,hw,hn,(realMenu_zero_iff _ _ (Nat.two_pow_pos _)).mpr ?_⟩
  exact hl.pull_thin (Subtype.val : ↥(supp w) → X) id (fun u => u.property)

theorem Stable.projected_expansion (hs : Stable f m a)
    (hr : 2 ≤ (bitMatrix f).rank) (hH : height (bitMatrix f).rank ≤ H)
    (hm : m ≤ H) (ha : 518*H^6 ≤ a) (hg : 0 < g) (hg' : g ≤ H)
    (hu : U ≤ columns f) (hsave : (bitMatrix f).rank + g ≤ g*dim U)
    (hp : 0 < dim S) (he : S ≤ Submodule.span ℝ (Set.range (features f m).col)) :
    H*dim S < dim (U*S) := by
  have hh := (height_pos _).trans_le hH
  have hb := feature_bound (f := f) le_rfl hH hm
  have hd := (ProductGrowth.mono he).trans ((finrank_span_range_col _).trans_le hb)
  by_contra! h
  obtain ⟨w,hw,hn,hlib⟩ := projection_library hH hg hg' hu hsave hp hd le_rfl h
  have hn' : (supp w).Nonempty := by
    by_contra h0
    exact hn (funext fun i => by_contra fun hi => h0 ⟨i,(mem_supp w i).mpr hi⟩)
  have hu' : Exposes (features f m) univ (supp w) := by
    obtain ⟨x,hx⟩ := hn'
    exact ⟨w,he hw,⟨x,mem_univ _,(mem_supp w x).mp hx⟩,fun y _ hy => (mem_supp w y).mpr hy⟩
  have hc := (hs.exposed ((Nat.mul_pos (by decide) (pow_pos hh 6)).trans_le ha) hu').trans
    (Nat.mul_le_mul_left _ hb)
  obtain ⟨M,hM,hc'⟩ := hlib.big hn'
  have hm : Fintype.card X ≤ M.card * 2^(price H + H + H^2) := by
    rw [pow_add 2 (price H + H),← Nat.mul_assoc,Nat.mul_comm M.card]
    exact hc.trans (Nat.mul_le_mul_right _ hc')
  have hx : 2*g*(price H+H+H^2+1) ≤ 518*H^6 := by
    have hl : H ≤ H^5 := by simpa using Nat.pow_le_pow_right hh (by decide : 1 ≤ 5)
    have hy := Nat.pow_le_pow_right hh (by decide : 2 ≤ 5)
    have hz : price H+H+H^2+1 ≤ 259*H^5 := by unfold price; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hg') hz).trans_eq (by ring)
  exact Exceptional.locked_of_stable hs hr hg (hx.trans ha) M hm hM

end LogRank
