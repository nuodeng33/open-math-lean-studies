module

public import RA18.ExcessSupport
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A local minimum needs strictly more active strategies than labels when the total cost is below the rank and every group of at most r+1 labels costs less than one. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

namespace Chart
variable (P : Chart T A w)

theorem projection (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) :
    ∃ G : Matrix ι ι ℝ, G.trace = (r:ℝ) ∧ ∀ S, G *ᵥ P.F S = P.C S := by
  let U := scaled A w
  have hf : Function.Injective U.mulVec := scaled_full ha hw
  have hg : (Uᵀ * U).PosDef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact PosDef.conjTranspose_mul_self U hf
  let L := (Uᵀ * U)⁻¹ * Uᵀ
  have hL : L * U = 1 := by
    rw [show L = (Uᵀ * U)⁻¹ * Uᵀ from rfl, Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit)
  refine ⟨U * L,?_,?_⟩
  · rw [Matrix.trace_mul_comm,hL]
    simp
  intro S
  have hb : Uᵀ *ᵥ P.F S = Uᵀ *ᵥ P.C S := by
    rw [← sub_eq_zero,← mulVec_sub,mulVec_transpose]
    funext k
    have h : (P.F S - P.C S) ⬝ᵥ (U *ᵥ Pi.single k 1) = 0 := P.orth S (Pi.single k 1)
    rw [mulVec_single_one] at h
    exact h
  have he : L *ᵥ P.F S = L *ᵥ P.C S := by
    unfold L
    rw [← mulVec_mulVec,← mulVec_mulVec,hb]
  rw [← mulVec_mulVec,he]
  obtain ⟨x,hx⟩ := P.proj S
  change P.C S = U *ᵥ x at hx
  rw [hx,mulVec_mulVec x L U,hL,one_mulVec]

theorem impossible (hm : Few T A w) (hc : T.card ≤ Fintype.card ι) (hn : P.Unit) :
    False := by
  obtain ⟨G,hg,hp⟩ := P.projection hm.full hm.pos
  have he := P.aligned hm hc hn
  have hd (i : ι) : G i i = w i := by
    obtain ⟨S,hi⟩ : ∃ S, P.F S i ≠ 0 := by
      by_contra! hh
      have h := hn i
      simp [hh] at h
    have hk := congrFun (hp S) i
    change ∑ k, G i k * P.F S k = P.C S i at hk
    have hs : i ∈ S.val := Classical.byContradiction fun h => hi (P.support S i h)
    rw [sum_eq_single i, P.inside S i hs] at hk
    · exact mul_right_cancel₀ hi hk
    · intro j _ hj
      rw [show P.F S j = 0 from Classical.byContradiction fun h =>
        hj (P.unique hm hc hn he h hi),mul_zero]
    · simp
  have ht : G.trace = ∑ i, w i := sum_congr rfl fun i _ => hd i
  exact hm.budget.1.ne (ht.symm.trans hg)

end Chart

theorem Local.excess (hl : Local T A w) :
    Fintype.card ι < T.card := by
  obtain ⟨V,H,u,hm,hc⟩ := choose_few hl
  obtain ⟨P⟩ := hm.toLocal.chart
  obtain ⟨Q,hn⟩ := P.normalize hm
  exact lt_of_not_ge fun h => Q.impossible hm (hc.trans h) hn

theorem minimum_zone (hm : Minimum A w) (hb : Zone r w) :
    Fintype.card ι < (tightSets A w).card := by
  let U := (univ : Finset (Finset ι)).filter fun S => S.card = r
  have hU (S) : S ∈ U ↔ S.card = r := by simp [U]
  have hf : ∀ᶠ d : Space ι r in 𝓝 (A,w), blocked U d → (∑ i, w i) ≤ ∑ i, d.2 i := by
    filter_upwards [regular hm.full hm.pos] with d h h'
    exact hm.least _ _ h.1 h.2 (fun S hc => h' S ((hU S).mpr hc))
  have he := at_active hm.full hm.pos hb (fun S => (hU S).mp)
    (fun S hs => hm.lost S ((hU S).mp hs)) hf
  have hh : active U (A,w) = tightSets A w := by
    ext S
    rw [active,mem_filter,hU,mem_tight]
  rw [← hh]
  exact he.excess

theorem minimum_more (hm : Minimum A w) (hr : 1 ≤ r) (hb : (∑ i, w i) < 1) :
    Fintype.card ι < (tightSets A w).card :=
  minimum_zone hm (Zone.small hm.pos hr hb)

end RA18.Weight.Excess
