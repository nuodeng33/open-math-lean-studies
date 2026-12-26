module

public import RankCompetition.NR01.TransferScaleAbsent
public import RankCompetition.NR01.SubsetBound

/-! The bound for a subset of columns gives a refinement
in small widths and also certifies minimality when one fewer
term is insufficient by the same bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Incidence
open RankCompetition.NR01.Odd Odd.Gon Fibers Restriction

variable {n r : ℕ}

theorem minimal (hn : 3 ≤ n) (hr : 3 ≤ r) (hu : r ≤ 12)
    (hc : capacity r < n) (h : Factors (slack n) (r+1)) : Exact n (r+1) := by
  refine ⟨h,fun s hs => ?_⟩
  by_contra! ht
  change Factors (slack n) s at hs
  have hw : Factors (restricted (id : Fin n → Fin n)) r := hs.pad (by omega)
  exact hc.not_ge (by simpa using column_bound Function.injective_id hn hr hu hw)

lemma subset_bound (hn : 3 ≤ n)
    {U V : Fin n → Fin r → ℝ} (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ j l, 0 ≤ V j l)
    {s : ℝ} (hs : 0 < s) (he : ∀ i j, ∑ l, U i l * V j l = s*G i j)
    (B : Finset (Fin r)) (hl : 3 ≤ Bᶜ.card) (hr : Bᶜ.card ≤ 12) :
    (missing V B).card ≤ capacity Bᶜ.card := by
  let φ := (Bᶜ : Finset (Fin r)).equivFin.symm
  let u : ↥(missing V B) → Fin n := Subtype.val
  rw [← Fintype.card_coe]
  apply column_bound (u := u) Subtype.val_injective hn hl hr
  refine ⟨fun i k => U i.rev (φ k) / s,fun k j => V (u j) (φ k),
    fun _ _ => div_nonneg (hu _ _) hs.le,fun _ _ => hv _ _,?_⟩
  intro i j
  have hh : ∑ l ∈ Bᶜ, U i.rev l*V (u j) l = s*G i.rev (u j) := by
    rw [← he]
    exact sum_subset (subset_univ _) fun l _ hl => by
      simp [u,(mem_filter.mp j.property).2 l (by simpa using hl)]
  have hf := φ.sum_comp (fun l : ↥(Bᶜ : Finset (Fin r)) => U i.rev l*V (u j) l)
  have h₁ : ∑ k, U i.rev (φ k)*V (u j) (φ k) = s*G i.rev (u j) :=
    hf.trans ((sum_subtype _ (fun _ => Iff.rfl) (fun l => U i.rev l*V (u j) l)).symm.trans hh)
  apply mul_left_cancel₀ hs.ne'
  rw [restricted,← Fin.rev_rev i,rev_entry,Fin.rev_rev,← h₁,mul_sum]
  exact sum_congr rfl fun _ _ => by field_simp

def room (s : ℕ) := if 3 ≤ s ∧ s ≤ 12 then min (seats s) (capacity s) else seats s

lemma room_small {m : ℕ} (hl : 3 ≤ m) (hu : m ≤ 12) : room m ≤ capacity m := by
  simp [room,hl,hu]

lemma room_bound [NeZero n] (hn : 3 ≤ n)
    {U V : Fin n → Fin r → ℝ} (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ j l, 0 ≤ V j l)
    {s : ℝ} (hs : 0 < s) (he : ∀ i j, ∑ l, U i l * V j l = s*G i j)
    (B : Finset (Fin r)) : (missing V B).card ≤ room Bᶜ.card := by
  have hh := missing_bound hn hu hv hs he B
  unfold room
  split
  next h => exact le_min hh (subset_bound hn hu hv hs he B h.1 h.2)
  exact hh

end RankCompetition.NR01.Transfer.Incidence
