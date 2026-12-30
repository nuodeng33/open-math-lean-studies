module

public import LogRank.ForkRanked
public import LogRank.SpreadFinite

/-! Transfer the entropy estimate to arbitrary postselected laws by pointwise domination. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Prism

open Finset Real
open scoped Classical
open LogRank.Spread LogRank.Fork LogRankConjecture
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {n k r m t : ℕ} {a b : ℝ}

theorem loss_dom (p v q : Law G) (ha : 0 ≤ a)
    (h : ∀ x, a * p.val x ≤ v.val x) :
    a * Fork.loss p q ≤ Fork.loss v q := by
  have hn (x : G) : 0 ≤ v.val x - a*p.val x := sub_nonneg.mpr (h x)
  have ht : ∑ x, (v.val x - a*p.val x) = 1-a := by
    rw [sum_sub_distrib,← Finset.mul_sum,total,total,mul_one]
  have hu : 0 ≤ 1-a := ht ▸ sum_nonneg fun x _ => hn x
  rcases hu.eq_or_lt with hz|hp
  · have he : a = 1 := (sub_eq_zero.mp hz.symm).symm
    have hw := (sum_eq_zero_iff_of_nonneg (s := univ) (fun x _ => hn x)).mp
      (ht.trans hz.symm)
    have hv : v = p := by
      apply Subtype.ext
      funext x
      simpa only [he,one_mul] using sub_eq_zero.mp (hw x (mem_univ x))
    rw [he,one_mul,hv]
  let w : Law G := ⟨fun x => (v.val x - a*p.val x) / (1-a),
    fun x => div_nonneg (hn x) hp.le, by rw [← sum_div,ht,div_self hp.ne']⟩
  let b : Law Bool := ⟨fun x => if x then a else 1-a,
    fun x => ite_nonneg ha hp.le, by simp⟩
  let X : Fork.Source G Bool := ⟨b,fun x => if x then p else w⟩
  have he : X.avg = v := by
    apply Subtype.ext
    funext x
    simp only [X,Fork.Source.avg,mix,E,Fintype.sum_bool,b,ite_true,Bool.false_eq_true,ite_false,w]
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  have hl := loss_mix X q
  rw [he] at hl
  apply le_trans _ hl
  simp only [X,E,Fintype.sum_bool,b,ite_true,Bool.false_eq_true,ite_false]
  have hd : 0 ≤ Fork.loss w q := sub_nonneg.mpr (entropy_add w q)
  linarith only [mul_nonneg hp.le hd]

omit [AddCommGroup G] in
theorem uniform_atomic {S : Finset G} (hs : S.Nonempty) (P : G → G) {y : G}
    (hy : y ∈ S.image P) :
    (S.card:ℝ)⁻¹ ≤ (law (uniformOn S hs) P).val y := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  let p := uniformOn S hs
  have h : (S.card:ℝ)⁻¹ = if P x = P x then p.val x else 0 := by
    simp [p,uniform_mem hs hx]
  rw [h]
  exact single_le_sum (f := fun z => if P z = P x then p.val z else 0)
    (fun z _ => ite_nonneg (nn p z) le_rfl) (mem_univ x)

theorem covered {S : Finset G} (hs : S.Nonempty) (P : G → G)
    (p q : Law G) (h : supp p ⊆ S.image P) (hb : 0 ≤ b)
    (hp : ∀ x, b * p.val x ≤ 1) :
    b * Fork.loss p q ≤ (S.card:ℝ) * Fork.loss (law (uniformOn S hs) P) q := by
  have hn : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  rw [mul_comm (S.card:ℝ),← div_le_iff₀ hn,mul_div_right_comm]
  apply loss_dom _ _ _ (div_nonneg hb hn.le)
  intro x
  by_cases hx : x ∈ supp p
  · apply le_trans _ (uniform_atomic hs P (h hx))
    rw [← mul_div_right_comm,← one_div]
    exact div_le_div_of_nonneg_right (hp x) hn.le
  rw [value_zero hx,mul_zero]
  exact nn _ _

end LogRank.Prism
