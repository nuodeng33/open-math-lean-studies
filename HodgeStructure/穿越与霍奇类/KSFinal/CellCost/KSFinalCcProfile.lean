import KSFinalCcCanonical

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {S T : Word} {p q : Counts a}

def profile (a : ℕ) (S : Word) : Counts a := fun i => (flux i S).natAbs

theorem profile_sum (a : ℕ) (S : Word) : profile a S=positive a S+negative a S := by
  funext i
  rw [profile,Pi.add_apply,positive,negative]
  omega

theorem Run.excess (h : Run a S p q) :
    ∃ r : Counts a, p+q=profile a S+(r+r) := by
  obtain ⟨r,hp,hq⟩ := h.plan.data
  refine ⟨r,?_⟩
  rw [hp,hq,profile_sum,add_add_add_comm]

theorem unsigned (hl : ∀ x∈S, live a x) (he : 2∣S.card)
    (ht : (2:ℤ)^(a+2)∣total a S) (v : Counts a) :
    (∃ p q, Run a S p q ∧ p+q=v) ↔
      allSigns a S ∧ ∃ r : Counts a, v=profile a S+(r+r) := by
  constructor
  · rintro ⟨p,q,h,rfl⟩
    exact ⟨made_signs h.makes,h.excess⟩
  rintro ⟨h,r,rfl⟩
  refine ⟨positive a S+r,negative a S+r,(exact_runs hl he ht).mpr ⟨h,r,rfl,rfl⟩,?_⟩
  rw [profile_sum,add_add_add_comm]

theorem Run.bound (h : Run a S p q) : profile a S≤p+q := by
  obtain ⟨r,hr⟩ := h.excess
  rw [hr]
  intro k
  simp only [Pi.add_apply]
  omega

theorem Run.tight (h : Run a S p q) :
    p+q=profile a S ↔ p=positive a S ∧ q=negative a S := by
  obtain ⟨r,hp,hq⟩ := h.plan.data
  rw [hp,hq,profile_sum,add_add_add_comm]
  simp

theorem budget (hl : ∀ x∈S, live a x) (he : 2∣S.card)
    (ht : (2:ℤ)^(a+2)∣total a S) (v : Counts a) :
    (∃ p q, Run a S p q ∧ p+q≤v) ↔ allSigns a S ∧ profile a S≤v := by
  constructor
  · rintro ⟨p,q,h,hh⟩
    exact ⟨made_signs h.makes,h.bound.trans hh⟩
  rintro ⟨h,hh⟩
  exact ⟨_,_,canonical hl ((criterion hl he ht).mp h),by rwa [← profile_sum]⟩

end CellCost
end
end KSFinal
