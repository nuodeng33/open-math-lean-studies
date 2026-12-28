module

public import LogRank.BlockTwistBase

/-! A product law loses a factor of at most four on each side when the
extra bit and the local output change on that side are fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m k d : ℕ}

private theorem heavy_label {A : Type} (U : Finset A) (p : A → ℝ) (f g : A → Bool) :
    ∃ (W : Finset A) (s t : Bool), W ⊆ U ∧
      (∀ x ∈ W, f x = s ∧ g x = t) ∧ (∑ x ∈ U, p x) ≤ 4*∑ x ∈ W, p x := by
  let l (x : A) : Letter := (f x,g x)
  let W (w : Letter) := U.filter fun x => l x = w
  obtain ⟨w, _, hw⟩ := univ.exists_max_image (fun w => ∑ x ∈ W w, p x) univ_nonempty
  refine ⟨W w,w.1,w.2,filter_subset _ _,?_,?_⟩
  · intro x hx
    exact Prod.mk.inj (show (f x,g x) = (w.1,w.2) from (mem_filter.mp hx).2)
  apply (sum_fiberwise U l p).symm.le.trans
  apply (sum_le_sum hw).trans
  rw [sum_const,card_univ,show Fintype.card Letter = 4 by simp [Letter],nsmul_eq_mul]
  norm_num

private theorem weight_price (hk : 4*(k+1) ≤ d+1) {p q r s : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hb : 1/((k:ℝ)+1)^2 ≤ p*q) (hr : p ≤ 4*r) (ht : q ≤ 4*s) :
    1/((d:ℝ)+1)^2 ≤ r*s := by
  have h : (4:ℝ)*(k+1) ≤ d+1 := by exact_mod_cast hk
  have he := hb.trans (mul_le_mul hr ht hq (hp.trans hr))
  have hu : 1 ≤ ((4:ℝ)*(k+1))^2*(r*s) := by
    rw [div_le_iff₀ (by positivity)] at he
    exact he.trans_eq (by ring)
  exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_left₀ (by positivity) h 2)).trans
      ((div_le_iff₀ (by positivity)).mpr (hu.trans_eq (mul_comm _ _)))

theorem twist_large_of_large (B : Board n) (u v : TwistInput n → Bool)
    (h : Large (relation B) k) (hk : 4*(k+1) ≤ d+1) : Large (twist B u v) d := by
  intro I J _ _ a b p q hp hP hq hQ
  obtain ⟨U,V,c,hs,hc⟩ := h I J (fun x => (a x).1) (fun y => (b y).1) p q hp hP hq hQ
  obtain ⟨W,s,w,hw,hw',hp'⟩ := heavy_label U p (fun x => (a x).2) (fun x => u (a x))
  obtain ⟨Z,t,z,hz,hz',hq'⟩ := heavy_label V q (fun y => (b y).2) (fun y => v (b y))
  refine ⟨W,Z,((c ^^ (s && t)) ^^ w) ^^ z,?_,?_⟩
  · exact weight_price hk (sum_nonneg fun x _ => hp x) (sum_nonneg fun y _ => hq y) hs hp' hq'
  intro x hx y hy
  rw [twist, hc x (hw hx) y (hz hy), (hw' x hx).1, (hw' x hx).2,
    (hz' y hy).1, (hz' y hy).2]

end LogRank.BlockLift
