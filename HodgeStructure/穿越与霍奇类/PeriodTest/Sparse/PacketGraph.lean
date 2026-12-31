import PacketWeight

/-! The Koszul graph on all monomial presentations of a given degree.
The edge condition consumes the sum of the two packets. -/
namespace SparseHiggs
open Finset
variable {ι C : Type*} [Fintype ι] [DecidableEq ι]
variable {m x y : ι → ℕ} {q : ℕ}

omit [DecidableEq ι] in
theorem residual (h : ∀ i, x i ≤ m i) :
    wt (fun i ↦ m i - x i) + wt x = wt m := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (h i)

theorem joint (hc : 2*q+1 ≤ wt m) (hx : Fit m q x) (hy : Fit m q y)
    (hne : x ≠ y) :
    ∃ z b, Fit m q z ∧ Fit m q b ∧ excess z y < excess x y ∧
      (∀ t, x t + b t ≤ m t) ∧ (∀ t, z t + b t ≤ m t) := by
  obtain ⟨hxm, hxc⟩ := hx
  obtain ⟨hym, hyc⟩ := hy
  obtain ⟨i,hi⟩ := moveIndex y x (hym.trans hxm.symm) (Ne.symm hne)
  obtain ⟨j,hj⟩ := moveIndex x y (hxm.trans hym.symm) hne
  have hfit : ∀ t, inc x j t ≤ m t := by
    intro t
    by_cases e : t = j
    · subst t
      simpa [inc] using Nat.le_trans hj (hyc j)
    · simpa [inc, e] using hxc t
  have hres := residual hfit
  rw [incWt] at hres
  obtain ⟨b,hb,hbc⟩ := chooseFit (fun i ↦ m i - inc x j i) q (by omega)
  refine ⟨inc (dec x i) j, b, ⟨?_, ?_⟩, ⟨hb, ?_⟩, ?_, ?_, ?_⟩
  · rw [incWt, decWt x i (by omega), hxm]
  · intro t
    exact le_trans (Nat.add_le_add_right (Nat.sub_le _ _) _) (hfit t)
  · exact fun t ↦ le_trans (hbc t) (Nat.sub_le _ _)
  · have h := stepDown x y hi hj
    omega
  · intro t
    have h : b t ≤ m t - inc x j t := hbc t
    specialize hfit t
    unfold inc at h hfit
    omega
  · intro t
    have h : b t ≤ m t - inc x j t := hbc t
    specialize hfit t
    unfold inc at h hfit
    unfold inc dec
    omega

theorem connected {x : ι → ℕ} (hc : 2*q+1 ≤ wt m) (f : (ι → ℕ) → C)
    (edge : ∀ u v, Fit m q u → Fit m q v → (∀ i, u i + v i ≤ m i) → f u = f v)
    (hx : Fit m q x) (hy : Fit m q y) : f x = f y := by
  by_cases h : x = y
  · rw [h]
  obtain ⟨z,b,hz,hb,hlt,hxb,hzb⟩ := joint hc hx hy h
  rw [edge x b hx hb hxb, ← edge z b hz hb hzb]
  exact connected hc f edge hz hy
termination_by excess x y

theorem dualExact (hc : 2*q+1 ≤ wt m) (f : (ι → ℕ) → C)
    (edge : ∀ u v, Fit m q u → Fit m q v → (∀ i, u i + v i ≤ m i) → f u = f v) :
    ∃! z, ∀ u, Fit m q u → z = f u := by
  obtain ⟨x,hx⟩ := chooseFit m q (by omega)
  exact ⟨f x, fun _ hu ↦ connected hc f edge hx hu, fun _ hz ↦ hz x hx⟩

end SparseHiggs
