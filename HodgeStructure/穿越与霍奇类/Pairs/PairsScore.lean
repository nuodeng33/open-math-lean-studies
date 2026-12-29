import PairsMenus
import SupportBounds

noncomputable section
namespace RootBudget

open StructureCompetition SupportChoice Finset
variable {ι B : Type} [Fintype ι] [DecidableEq ι]
variable {S : B → Word ι → Prop} {r j : ℕ}

theorem completeUpper (hj : 1 ≤ j) (hr : j ≤ r) (hf : FitsWith S j) :
    faceScore (accepted S) r ≤ Real.sqrt (((j:ℝ)-1)/j) := by
  classical
  obtain ⟨T,ht,hc⟩ := hf
  have he : T.Nonempty := by
    obtain ⟨b,hb,_⟩ := hc (fun _ => false)
    exact ⟨b,hb⟩
  apply score_upper (accepted S) T he (ht.trans hr)
  intro i
  obtain ⟨b,hb,hbi⟩ := hc i
  have hs : T.filter (fun b => i ∉ accepted S b) ⊂ T := by
    refine ⟨filter_subset _ _,fun h => ?_⟩
    exact ((mem_filter.mp (h hb)).2) ((membership _ _).mpr hbi)
  have hcnt : missCount (accepted S) T i + 1 ≤ T.card := card_lt_card hs
  have hl : (missCount (accepted S) T i : ℝ) + 1 ≤ T.card := by exact_mod_cast hcnt
  have hl' : (T.card:ℝ) ≤ j := by exact_mod_cast ht
  have h0 : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hj)
  rw [←mul_div_assoc,le_div_iff₀ h0]
  nlinarith [mul_le_mul_of_nonneg_right hl h0.le]

variable [Nonempty B]

theorem emptyLower (hr : 1 ≤ r) (h : ¬FitsWith S r) :
    faceScore (accepted S) r = 1 := by
  apply no_cover (accepted S) hr
  intro T _ ht
  by_contra! hn
  exact h ⟨T,ht,fun i => by
    obtain ⟨b,hb,he⟩ := hn i
    exact ⟨b,hb,(membership _ _).mp he⟩⟩



end RootBudget
