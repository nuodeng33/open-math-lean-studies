module

public import RankCompetition.NR01.TransferSweepCapacity

/-! Erasing a block of labels. Every position avoiding that
block survives in a single smaller diagram and therefore
counts against the capacity of its complement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Incidence
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ} [NeZero n]

def missing (U : Fin n → Fin r → ℝ) (B : Finset (Fin r)) :=
  univ.filter fun i => ∀ l ∈ B, U i l = 0

def localMap (U : Fin n → Fin r → ℝ) (B : Finset (Fin r)) : Map n B where
  toFun x := ∑ l : B, x l • fun i => U i l
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [mul_smul,smul_sum]

omit [NeZero n] in
lemma local_nn {U : Fin n → Fin r → ℝ} (hu : ∀ i l, 0 ≤ U i l)
    (B : Finset (Fin r)) : Positive (localMap U B) := by
  intro x hx j
  simp only [localMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_nonneg fun _ _ => mul_nonneg (hx _) (hu _ _)

theorem missing_bound (hn : 3 ≤ n)
    {U V : Fin n → Fin r → ℝ} (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ j l, 0 ≤ V j l)
    {s : ℝ} (hs : 0 < s) (he : ∀ i j, ∑ l, U i l * V j l = s*G i j)
    (B : Finset (Fin r)) : (missing V B).card ≤ seats Bᶜ.card := by
  obtain ⟨T,ht,hc,hh⟩ := chart_exists (local_nn hu Bᶜ) (hull n) (seats_bound _)
  rw [Fintype.card_coe] at hh
  have hp (j) (hj : j ∈ missing V B) : column j ∈ T.image (fun v => (mass n v)⁻¹ • v) := by
    let x := fun l : ↥(Bᶜ : Finset (Fin r)) => V j l / s
    have hx : ∀ l, 0 ≤ x l := fun _ => div_nonneg (hv _ _) hs.le
    have hE : localMap U Bᶜ x = column j := by
      ext i
      have ht : ∑ l ∈ Bᶜ, U i l*V j l = s*G i j := by
        rw [← he]
        exact sum_subset (subset_univ _) (fun l _ hl => by simp [(mem_filter.mp hj).2 l (by simpa using hl)])
      have hw : (∑ l : ↥(Bᶜ : Finset (Fin r)), U i l*V j l) = s*G i j :=
        (sum_subtype _ (fun _ => Iff.rfl) (fun l => U i l*V j l)).symm.trans ht
      change _ = G i j
      rw [← mul_div_cancel_left₀ (G i j) hs.ne',← hw,Finset.sum_div]
      simp only [localMap,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
        Pi.smul_apply,smul_eq_mul,x]
      exact sum_congr rfl fun _ _ => by ring
    have hm : localMap U Bᶜ x ≠ 0 := by
      rw [hE]
      intro hz
      have hh := mass_column hn j
      rw [hz,map_zero] at hh
      exact zero_ne_one hh
    obtain ⟨v,hdl,_,hz⟩ := hc x hx hm (by rw [hE];exact column_mem _) 0 (by simp)
    obtain ⟨hu,hv,hp⟩ := ht v hdl
    rw [hE] at hz
    have hw := wave_projection (i := j) hn hu hp hv hz
    exact mem_image.mpr ⟨v,hdl,hw⟩
  have hs : Set.InjOn (@column n) (missing V B) := by
    intro i _ j _ e
    have he' := congrArg (point n) e
    rw [point_column hn,point_column hn] at he'
    exact root_inj n he'
  rw [← card_image_of_injOn hs]
  refine (card_le_card ?_).trans ((card_image_le (f := fun v => (mass n v)⁻¹ • v)).trans hh)
  intro v hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  exact hp j hj

end RankCompetition.NR01.Transfer.Incidence
