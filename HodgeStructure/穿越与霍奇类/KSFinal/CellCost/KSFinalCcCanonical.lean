import KSFinalCcRealize

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {S : Word} {p q : Counts a}

def positive (a : ℕ) (S : Word) : Counts a := fun k => (flux k S).toNat
def negative (a : ℕ) (S : Word) : Counts a := fun k => (-flux k S).toNat

theorem Plan.data (h : Plan S p q) :
    ∃ r : Counts a, p=positive a S+r ∧ q=negative a S+r := by
  refine ⟨fun k => min (p k) (q k),?_,?_⟩
  · funext k
    rw [Pi.add_apply,positive,h.balance k]
    omega
  funext k
  rw [Pi.add_apply,negative,h.balance k]
  omega

theorem Plan.canonical (h : Plan S p q) : Plan S (positive a S) (negative a S) := by
  obtain ⟨r,hp,hq⟩ := h.data
  rw [hp,hq,Plan,output_add] at h
  exact h.trans (Compatible.pad _ (output_pad r))

theorem Plan.inflate (h : Plan S p q) (r : Counts a) : Plan S (p+r) (q+r) := by
  rw [Plan,output_add]
  exact Compatible.trans h (Compatible.pad _ (output_pad r)).flip

theorem canonical (hl : ∀ x∈S, live a x) (h : Makes a S) :
    Run a S (positive a S) (negative a S) := by
  obtain ⟨p,q,hp⟩ := plan_of_makes hl h
  exact hp.canonical.run

theorem all_runs (hl : ∀ x∈S, live a x) :
    Run a S p q ↔ Makes a S ∧ ∃ r : Counts a, p=positive a S+r ∧ q=negative a S+r := by
  refine ⟨fun h => ⟨h.makes,h.plan.data⟩,?_⟩
  rintro ⟨h,r,rfl,rfl⟩
  exact ((canonical hl h).plan.inflate r).run

/-- Complete assembly-cost law in terms of actual odd multiplier readings. -/
theorem exact_runs (hl : ∀ x∈S, live a x) (he : 2∣S.card)
    (ht : (2:ℤ)^(a+2)∣total a S) :
    Run a S p q ↔ allSigns a S ∧ ∃ r : Counts a,
      p=positive a S+r ∧ q=negative a S+r := by
  rw [all_runs hl,criterion hl he ht]

end CellCost
end
end KSFinal
