module

public import RA18.MixBalance
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! One deformation defeats every law that was optimal at the original table. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder Filter Topology
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ} {i : Fin n} {F : Table n r}


variable {p : Choice n r → ℝ}

theorem charged (hw : ∀ i, 0 < w i) (hf : saddle V w F)
    (h : Works V (∑ j, w j) F p) (i : Fin n) (k : Fin n) :
    Loads F p k = Loads F p i := by
  have ht := sum_pos (s := univ) (fun j _ => hw j) ⟨i,mem_univ _⟩
  exact mul_left_cancel₀ ht.ne' ((h.tight hw hf k).trans (h.tight hw hf i).symm)

theorem price_other (hn : 2 ≤ n) (hw : ∀ j, 0 < w j) (i : Fin n) :
    w i < ∑ j, w j := by
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({i} : Finset (Fin n))) (t := univ) (by simp;omega)
  have hh : 0 < ∑ k ∈ univ.erase i, w k := sum_pos (fun k _ => hw k)
    ⟨j,mem_erase.mpr ⟨by simpa using hj,mem_univ _⟩⟩
  rw [← sum_erase_add _ _ (mem_univ i)]
  exact lt_add_of_pos_left _ hh

theorem aggreg (hw : ∀ j, 0 < w j) (hf : saddle V w F)
    (h : Works V (∑ j, w j) F p) (i : Fin n) {G : Table n r}
    (hle : ∀ j, j ≠ i → Loads G p j ≤ Loads F p j) :
    ∑ j, w j * Loads G p j +
      ((∑ j, w j) - w i) * (Loads G p i - Loads F p i) ≤
        (∑ j, w j) * Loads G p i := by
  have hsub : ∑ j ∈ univ.erase i, w j * Loads G p j ≤
      ∑ j ∈ univ.erase i, w j * Loads F p i :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      ((hle j (mem_erase.mp hj).1).trans_eq (charged hw hf h i j)) (hw j).le
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ w (mem_univ i)]
  rw [← sum_mul] at hsub
  linarith only [hsub]

theorem escape_laws (hv : Vᵀ * V = 1) (hn : 2 ≤ n)
    (hw : ∀ j, 0 < w j) (hi : w i < sq (Vᵀ *ᵥ Pi.single i 1)) (hf : saddle V w F) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ hs : 0 ≤ s, ∀ p : Choice n r → ℝ,
      Works V (∑ j, w j) F p → ¬ Works V (∑ j, w j) (move F i s hs) p := by
  let c := (∑ j, w j) - w i
  have hc : 0 < c := sub_pos.mpr (price_other hn hw i)
  have hq (J : Choice n r) := slope hv hi (F.supp J) (F.nz J) hc (hf J).1 (hf J).2
  filter_upwards [Filter.eventually_all.mpr hq] with s h hs p hp hk
  let G := move F i s hs
  have he (J) : error V w (G.f J) / sq (G.f J) ≤
      c * (mass (G.f J) i - mass (F.f J) i) := (h J).1
  obtain ⟨J,hJ,hx⟩ := hp.detect hw hf i
  have hh : (∑ K, p K * (error V w (G.f K) / sq (G.f K))) <
        ∑ K, p K * (c * (mass (G.f K) i - mass (F.f K) i)) :=
    sum_lt_sum (fun K _ => mul_le_mul_of_nonneg_left (he K) (hp.1 K))
      ⟨J,mem_univ _,mul_lt_mul_of_pos_left ((h J).2 hx) hJ⟩
  rw [← costs] at hh
  have hsum : (∑ K, p K * (c * (mass (G.f K) i - mass (F.f K) i))) =
      c * (Loads G p i - Loads F p i) := by
    unfold Loads
    rw [← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsum] at hh
  have hb := aggreg hw hf hp i (G := G) (fun j hj => sum_le_sum fun K _ =>
    mul_le_mul_of_nonneg_left (off_le hj (F.nz K) hs) (hp.1 K))
  exact ((sub_lt_iff_lt_add'.mp hh).trans_le hb).not_ge (hk.2.2 i)

end RA18.Weight.Mixture
