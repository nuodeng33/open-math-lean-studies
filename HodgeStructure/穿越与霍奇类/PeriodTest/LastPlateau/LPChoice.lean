import LPSums

namespace LastPlateau

def Stable (a : ℕ → ℕ) : Prop := ∀ i : ℕ, a i ≤ i → a (i+1) ≤ a i

def Hit (a : ℕ → ℕ) (i : ℕ) : Prop := 0 < a i ∧ a i ≤ i ∧ a (i+1) = a i

theorem descend {a : ℕ → ℕ} (h : Stable a) {i j : ℕ} (hi : a i ≤ i) (hij : i ≤ j) :
    a j ≤ a i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (h j (by omega)).trans ih

theorem strict_drop {a : ℕ → ℕ} (h : Stable a) {i j : ℕ}
    (hi : a i ≤ i) (hij : i ≤ j) (hj : 0 < a j) (hn : ¬Hit a j) :
    a (j+1) < a j := by
  have := descend h hi hij
  have hx := h j (by omega)
  unfold Hit at hn
  omega

theorem witness {a : ℕ → ℕ} {N : ℕ} (h : Stable a)
    (ha : ∀ i < N, 0 < a i) (he : a N = 0) {L : ℝ}
    (hL : 0 ≤ L) (hs : mass a N ≤ L^2) (hm : L*mass a N < moment a N) :
    ∃ j < N, Hit a j := by
  by_contra hk
  have h₀ : ∃ i : ℕ, a i ≤ i := ⟨N,by omega⟩
  let m := Nat.find h₀
  have hs' : a m ≤ m := Nat.find_spec h₀
  have hn : m ≤ N := Nat.find_min' h₀ (by omega : a N ≤ N)
  have hr : ∀ i < m, i+1 ≤ a i := fun i hi ↦ by
    have := Nat.find_min h₀ (show i < Nat.find h₀ from hi)
    omega
  let z := N-m
  let b := fun i ↦ a (m+i)
  have hf : ∀ i < z, b (i+1) < b i := by
    intro i hi
    have hx : m+i < N := by unfold z at hi; omega
    change a (m+(i+1)) < a (m+i)
    rw [← Nat.add_assoc]
    exact strict_drop h hs' (Nat.le_add_right _ _) (ha _ hx)
      (fun hh ↦ hk ⟨_,hx,hh⟩)
  obtain ⟨-, -,hz,ht⟩ := fall b z hf
  obtain ⟨hd,hc,hp⟩ := ramp a m hr
  have hx := split a m z
  rw [show m+z=N by unfold z; omega] at hx
  change mass a N = mass a m + mass b z ∧
    moment a N = moment a m + m*mass b z + moment b z at hx
  have hz' : 0 ≤ (z : ℝ) := Nat.cast_nonneg _
  have hm' : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hδ : (m : ℝ) ≤ mass a N := by linarith only [hx.1,hd,hz,hz']
  apply hm.not_ge
  apply high_start _ _ _ _ _ _ _ hm' hz' hL (hm'.trans hδ) hs hδ _ hz ht
  · rw [hx.1,hx.2]
    linarith only [hp]
  · linarith only [hc,hx.1]

theorem last_hit {a : ℕ → ℕ} {N : ℕ} (h : ∃ j < N, Hit a j) :
    ∃ k < N, Hit a k ∧ ∀ j, k < j → j < N → ¬ Hit a j := by
  classical
  let g := (Finset.range N).filter (fun j ↦ Hit a j)
  have hh (j) : j ∈ g ↔ j < N ∧ Hit a j := by
    simp only [g,Finset.mem_filter,Finset.mem_range]
  have hn : g.Nonempty := by
    obtain ⟨j,hj,hi⟩ := h
    exact ⟨j,(hh j).mpr ⟨hj,hi⟩⟩
  obtain ⟨hk,hi⟩ := (hh _).mp (g.max'_mem hn)
  exact ⟨_,hk,hi,fun j hj hn' hi' ↦ hj.not_ge (g.le_max' _ ((hh j).mpr ⟨hn',hi'⟩))⟩

theorem partition {a : ℕ → ℕ} {N k : ℕ} (h : Stable a)
    (ha : ∀ i < N, 0 < a i) (he : a N = 0)
    (hk : k < N) (hh : Hit a k) (ht : ∀ j, k < j → j < N → ¬ Hit a j) :
    k+2 ≤ N ∧ (∀ i < k+2, min (i+1) (a k) ≤ a i) ∧
    a (k+2) < a k ∧
    ∀ i < N-(k+2), a (k+2+(i+1)) < a (k+2+i) := by
  obtain ⟨hs,hk',hx⟩ := hh
  have hl : k+2 ≤ N := by
    by_contra hn
    rw [show N=k+1 by omega] at he
    omega
  have hdrop (j) (hj : k < j) (hn : j < N) :
      a (j+1) < a j := strict_drop h hk' hj.le (ha j hn) (ht j hj hn)
  refine ⟨hl,?_,?_,?_⟩
  · intro i hi
    by_cases hij : i ≤ k
    · by_cases hy : a i ≤ i
      · have := descend h hy hij
        omega
      omega
    rw [show i = k+1 by omega]
    omega
  · rw [← hx]
    exact hdrop (k+1) (by omega) (by omega)
  · intro i hi
    rw [← Nat.add_assoc]
    exact hdrop _ (by omega) (by omega)

end LastPlateau