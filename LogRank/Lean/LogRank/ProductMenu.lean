module

public import LogRank.ProductMoment
public import LogRank.StableSupport
public import LogRank.LocalApprox

/-!
From a single cheap space product to a menu on a polynomial support.
The low-rank term may use arbitrary reals. It need not be a coordinate
projection, a Boolean matrix, or a subset of the original labels.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank

open Finset Matrix ProductGrowth Caps
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {r d K m a : ℕ}

def SmallProduct (f : X → Y → Bool) (r m K : ℕ) : Prop :=
  ∃ (c : Fin r → Y) (B : Matrix X (Fin r) ℝ) (V S : Space X),
    Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
      Submodule.span ℝ (Set.range (bitMatrix f).col) ∧
    B.rank + 1 ≤ (r+1)/2 ∧
    (∀ x, normSq ((bitMatrix f).row x ∘ c - B.row x) ≤ (r:ℝ)+1) ∧
    (1 : X → ℝ) ∈ V ∧
    (∀ i, (fun x => bitMatrix f x (c i) - B x i) ∈ V) ∧
    S ≤ Submodule.span ℝ (Set.range (features f m).col) ∧
    0 < dim S ∧ dim (V*S) ≤ K*dim S

omit [Fintype Y] in
theorem SmallProduct.certificate (h : SmallProduct f r m K)
    (hd : (features f m).rank ≤ 2^d) :
    ∃ w ∈ Submodule.span ℝ (Set.range (features f m).col), w ≠ 0 ∧
      Certificate (strip f (supp w)) r (2*K) d := by
  obtain ⟨c,B,V,S,hc,hB,hn,h₁,hv,hs,hp,hK⟩ := h
  let v (x : X) := (bitMatrix f).row x ∘ c - B.row x
  obtain ⟨w,hw,hnz,hctrl⟩ := control_on_support (v := v) h₁ hv hp hK
  let l := (Subtype.val : ↥(supp w) → X)
  have he : dim S ≤ 2^d :=
    (Submodule.finrank_mono hs).trans ((finrank_span_range_col _).trans_le hd)
  refine ⟨w,hs hw,hnz,c,B.submatrix l id,?_,?_,fun x => hn _,hctrl d he⟩
  · have hh := congrArg (Submodule.map (LinearMap.funLeft ℝ ℝ l)) hc
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_span,← Set.range_comp] at hh
    exact hh
  exact (Nat.add_le_add_right (B.rank_submatrix_le l id) 1).trans hB

theorem SmallProduct.menu (h : SmallProduct f r m K) (hK : 0 < K)
    (hd : 0 < d) (hs : (features f m).rank ≤ 2^d) :
    ∃ w ∈ Submodule.span ℝ (Set.range (features f m).col), w ≠ 0 ∧
      realMenuError (strip f (supp w)) (shrink r)
        (Caps.size (2*K) d r * ((bitMatrix (strip f (supp w))).rank+1)) = 0 := by
  obtain ⟨w,hw,hz,hc⟩ := h.certificate hs
  exact ⟨w,hw,hz,hc.menu (by omega) hd⟩

theorem Stable.product_obstruction {h : ℕ} (hs : Stable f m a)
    (hr : 2 ≤ (bitMatrix f).rank) (hK : 0 < K) (hd : 0 < d)
    (hc : (features f m).rank ≤ 2^d)
    (hcost : Caps.size (2*K) d (bitMatrix f).rank * 2^d ≤ 2^h)
    (ha : 4*(h+1) ≤ a) : ¬ SmallProduct f (bitMatrix f).rank m K := by
  intro hp
  obtain ⟨w,hw,hz,hm⟩ := hp.certificate hc
  have hx : ∃ x, w x ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  have hu : Exposes (features f m) univ (supp w) := by
    obtain ⟨x,hx⟩ := hx
    exact ⟨w,hw,⟨x,mem_univ _,hx⟩,fun y _ hy => (mem_supp w y).mpr hy⟩
  have hmass := hs.exposed (by omega) hu
  obtain ⟨A,_,hA,ht⟩ := hm.extracts (by omega) hd univ
  rw [card_univ,Fintype.card_coe] at hA
  have hbig : Fintype.card X ≤ (ambient A).card * 2^h := by
    rw [stable_ambient_card]
    refine (hmass.trans (Nat.mul_le_mul hA hc)).trans ?_
    rw [mul_comm _ A.card,mul_assoc]
    exact Nat.mul_le_mul_left _ hcost
  have han : Fintype.card X * Fintype.card Y ≤
      (ambient A).card*(univ : Finset Y).card * 2^h := by
    rw [card_univ,mul_right_comm (ambient A).card]
    exact Nat.mul_le_mul_right _ hbig
  let l (x : ↥(ambient A)) : ↥A :=
    ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
  have he (x : ↥(ambient A)) : (l x).val.val = x.val :=
    (mem_ambient.mp x.property).choose_spec.2
  have hi := rank_pullInputs (strip (strip f (supp w)) A) l
    (Subtype.val : ↥(univ : Finset Y) → Y)
  simp only [strip,he] at hi
  exact (hs.no_dense_shrink hr ha _ _ han).not_ge (hi.trans ht)

end LogRank
