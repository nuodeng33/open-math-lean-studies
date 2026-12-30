import KSFinalSfSkip

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {r : ℕ} {W : Tag r → Word}

theorem Family.price (h : Family r W) (n : Tag r→ℕ) (j : Tag r) (hj : ∀ i,n j≤n i) :
    IsLeast {m | Build (depth r) (packet W n) m} ((∑ i,n i)-n j) :=
  ⟨h.upper n hj,fun _ hm => h.lower n hm j⟩

theorem Family.proper (h : Family r W) (n : Tag r→ℕ) {j : Tag r} (hj : n j=0) :
    IsLeast {m | Build (depth r) (packet W n) m} (∑ i,n i) := by
  simpa only [hj,Nat.sub_zero] using h.price n j (fun i => hj.le.trans (Nat.zero_le _))

theorem Family.full (h : Family r W) :
    IsLeast {m | Build (depth r) (∑ i, W i) m} (r+1) := by
  simpa [packet,Tag] using h.price (fun _ => 1) 0 (fun _ => le_refl _)

theorem Family.same_multiplicity (h : Family r W) (b : ℕ) :
    IsLeast {m | Build (depth r) (b • ∑ i, W i) m} ((r+1)*b) := by
  have hh := h.price (fun _ => b) 0 (fun _ => le_refl _)
  simpa only [packet,← Finset.smul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,show (r+2)*b-b=(r+1)*b by rw [Nat.succ_mul];omega] using hh

/-- For every k=r+2 there are k genuine Hodge surface words. On
    nonnegative multiplicities their minimum assembly cost is the sum
    minus the minimum multiplicity, even allowing every surface word. -/
theorem all_orders (r : ℕ) : ∃ W : Tag r→Word,
    (∀ i, (W i).card=4 ∧ (∀ x∈W i, live (depth r) x) ∧ allSigns (depth r) (W i)) ∧
    (∀ n : Tag r→ℕ, ∀ j, (∀ i,n j≤n i) →
      IsLeast {m | Build (depth r) (packet W n) m} ((∑ i,n i)-n j)) ∧
    (∀ n : Tag r→ℕ, (∃ j,n j=0) →
      IsLeast {m | Build (depth r) (packet W n) m} (∑ i,n i)) ∧
    IsLeast {m | Build (depth r) (∑ i, W i) m} (r+1) := by
  obtain ⟨W,h⟩ := family_exists r
  refine ⟨W,fun i => ⟨(h i).1,(h.one i).live_all,made_signs (h.one i).makes⟩,
    h.price,?_,h.full⟩
  rintro n ⟨j,hj⟩
  exact h.proper n hj

end Surface
end
end KSFinal
