import PanelSpan

/-! The input inequalities on h express the small-value range of
    Macaulay and Gotzmann. The argument checks the stopping index,
    including the case of initial codimension zero. -/
namespace PanelDegree

def descent (h : ℕ → ℕ) : Prop := ∀ i, h (i+1) ≤ h i

def persists (h : ℕ → ℕ) : Prop :=
  ∀ i, h (i+1) = h i → ∀ j, i ≤ j → h j = h i

theorem decrease (h : ℕ → ℕ) (d : descent h) (m : ℕ)
    (hs : ∀ i, i < m → h (i+1) ≠ h i) : m + h m ≤ h 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := ih (fun i hlt => hs _ (by omega))
    have hi := hs m (by omega)
    have hj := d m
    omega

theorem stable (h : ℕ → ℕ) (d : descent h) (hs : persists h) :
    ∀ j, h 0 ≤ j → h j = h (h 0) := by
  by_cases e : ∃ i, i < h 0 ∧ h (i+1) = h i
  · obtain ⟨i,hi,he⟩ := e
    intro j hj
    rw [hs i he j (by omega),hs i he (h 0) (by omega)]
  · have h₀ := decrease h d (h 0) (fun i hi ht => e ⟨i,hi,ht⟩)
    have ht := d (h 0)
    exact hs (h 0) (by omega)

theorem twist {n m b B j a D : ℕ} (hb : b ≤ B)
    (hm : (n+1)*(B+1)+n < m) (hj : j ≤ n+1) (ha : a ≤ n) :
    D ≤ D * (m - (j*(b+1)+a)) := by
  have he : j*(b+1) ≤ (n+1)*(B+1) := Nat.mul_le_mul hj (Nat.succ_le_succ hb)
  simpa using Nat.mul_le_mul_left D (show 1 ≤ m - (j*(b+1)+a) by omega)

open Module

theorem selection {k A R : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup R] [Module k R] [Module.Finite k R]
    {n p c m : ℕ} (W : Submodule k R) (f : Fin (n+1) → A →ₗ[k] R)
    (hc : finrank k (R ⧸ W) ≤ p+1+c)
    (hm : (n+1)*((n+1)*(p+1+c)+1)+n < m) :
    ∃ U : Submodule k A, (∀ x, x ∈ U ↔ ∀ i, f i x ∈ W) ∧
       ∀ h : ℕ → ℕ, h 0 = finrank k (A ⧸ U) → descent h → persists h →
       (∀ j, h 0 ≤ j → h j = h (h 0)) ∧
       (∀ j a D : ℕ, j ≤ n+1 → a ≤ n → D ≤ D * (m - (j*(h 0 + 1) + a))) := by
  obtain ⟨U,hu,he⟩ := PanelSpan.keep W f hc
  refine ⟨U,he,fun h h₀ d hs => ⟨stable h d hs,?_⟩⟩
  intro j a D hj ha
  exact twist (h₀.le.trans hu) hm hj ha

end PanelDegree
