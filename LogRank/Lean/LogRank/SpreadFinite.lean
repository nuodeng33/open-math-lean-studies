module

public import LogRank.SpreadCoset

/-! An elementary abelian two-group with small doubling has a dense piece in a coset. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


theorem uniform_mem {s : Finset A} (h : s.Nonempty) {x : A} (hx : x ∈ s) :
    (uniformOn s h).val x = (s.card:ℝ)⁻¹ := by simp [uniformOn,hx]

theorem uniform_support {s : Finset A} (h : s.Nonempty) :
    supp (uniformOn s h) = s := by
  have hc := card_pos.mpr h
  ext x
  by_cases hx : x ∈ s
  · simpa only [mem_supp,uniform_mem h hx,hx,iff_true] using
      (by positivity : 0 < (s.card:ℝ)⁻¹)
  simp [uniformOn,hx]

theorem uniform_entropy {s : Finset A} (h : s.Nonempty) :
    H (uniformOn s h) = log (s.card:ℝ) := by
  rw [H_eq]
  conv_rhs => rw [← E_const (uniformOn s h) (log (s.card:ℝ))]
  apply E_eq
  intro x hx
  have he := mem_supp.mpr hx
  rw [uniform_support] at he
  rw [uniform_mem h he,log_inv,neg_neg]

variable [AddCommGroup G]

def sums (s t : Finset G) := (s ×ˢ t).image fun x => x.1+x.2

omit [Fintype G] in
theorem in_sums {s t : Finset G} {x y : G} (hx : x ∈ s) (hy : y ∈ t) :
    x+y ∈ sums s t := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem plus_support (p q : Law G) : supp (plus p q) ⊆ sums (supp p) (supp q) := by
  intro x hx
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := law_witness (p := pair p q) (f := fun z => z.1+z.2) (mem_supp.mp hx)
  change 0 < p.val a * q.val b at ha
  exact in_sums (mem_supp.mpr (pos_of_mul_pos_left ha (nn q b)))
    (mem_supp.mpr (pos_of_mul_pos_right ha (nn p a)))

theorem uniform_bill {s : Finset G} (h : s.Nonempty) {K : ℕ} (hk : 0 < K)
    (hd : (sums s s).card ≤ K * s.card) :
    exp (257 * R (uniformOn s h) (uniformOn s h)) ≤ (K:ℝ)^514 := by
  let p := uniformOn s h
  have hs := plus_support p p
  rw [show supp p = s from uniform_support h] at hs
  have hb := card_pos.mpr ((supp_ne _).mono hs)
  have hc := card_pos.mpr h
  have hl := (entropy_supp _ hs).trans
    (log_le_log (by positivity) (show ((sums s s).card:ℝ) ≤ (K:ℝ) * s.card by exact_mod_cast hd))
  rw [log_mul (by positivity) (by positivity)] at hl
  have hu : H p = log (s.card:ℝ) := uniform_entropy h
  change exp (257 * R p p) ≤ _
  rw [← Real.exp_log (by positivity : (0:ℝ) < K)]
  rw [← Real.exp_natCast_mul,exp_le_exp,R]
  push_cast
  linarith only [hl,hu]

end LogRank.Spread
