import RealRecover
open Finset Polynomial
open scoped Classical
noncomputable section
namespace OrderWindow

variable {T : Finset ℕ} {s : ℕ}

/-- Take the initial segment to preserve all successive gaps. -/
theorem alternating_cut (h : Alternates T) (hs : s ≤ T.card) :
    ∃ U ⊆ T, U.card = s ∧ Alternates U := by
  generalize hd : T.card = d
  induction d using Nat.strong_induction_on generalizing T with
  | ind d ih =>
    by_cases eq : T.card = s
    · exact ⟨T,Subset.rfl,eq,h⟩
    have hn : T.Nonempty := card_pos.mp (by omega)
    let a := T.max' hn
    have ha : a ∈ T := T.max'_mem hn
    have hcard : (T.erase a).card = T.card-1 := card_erase_of_mem ha
    have ht : Alternates (T.erase a) := by
      intro x hx y hy hl hgap
      obtain ⟨_,hx⟩ := mem_erase.mp hx
      obtain ⟨_,hy⟩ := mem_erase.mp hy
      refine h x hx y hy hl fun z hz hxz hzy => hgap z ?_ hxz hzy
      exact mem_erase.mpr ⟨ne_of_lt (hzy.trans_le (T.le_max' y hy)),hz⟩
    obtain ⟨U,hu,hs',halt⟩ := ih (T.erase a).card (by omega) ht (by omega) rfl
    exact ⟨U,hu.trans (erase_subset _ _),hs',halt⟩

/-- A sparse signal specified by a cardinality budget. The support itself
is hidden from the recovery procedure. -/
structure Signal (s : ℕ) where
  sites : Finset ℝ
  nz : (0:ℝ) ∉ sites
  size : sites.card ≤ s
  mass : ℝ → ℝ

def Signal.value (v : Signal s) (k : ℕ) : ℝ :=
  ∑ x ∈ v.sites, v.mass x * x^k

def Signal.extend (v : Signal s) (x : ℝ) := if x ∈ v.sites then v.mass x else 0

theorem Signal.expand (v : Signal s) {S : Finset ℝ} (hs : v.sites ⊆ S) (k : ℕ) :
    v.value k = ∑ x ∈ S, v.extend x * x^k := by
  calc
    _ = ∑ x ∈ v.sites, v.extend x * x^k :=
      sum_congr rfl fun x hx => by simp [Signal.extend,hx]
    _ = _ := sum_subset hs (fun x _ hx => by simp [Signal.extend,hx])

theorem identify (u v : Signal s) (ht : Alternates T) (hc : 2*s ≤ T.card)
    (h : ∀ k ∈ T, u.value k = v.value k) (x : ℝ) : u.extend x = v.extend x := by
  let S := u.sites ∪ v.sites
  have h0 : 0 ∉ S := notMem_union.mpr ⟨u.nz,v.nz⟩
  have hs : S.card ≤ T.card :=
    (card_union_le _ _).trans ((Nat.add_le_add u.size v.size).trans (by omega))
  obtain ⟨U,hu,hu',ha⟩ := alternating_cut ht hs
  by_cases hx : x ∈ S
  · apply alternating_recover hu' h0 ha u.extend v.extend _ x hx
    intro k hk
    rw [← u.expand subset_union_left,← v.expand subset_union_right,h k (hu hk)]
  simp only [S,mem_union,not_or] at hx
  simp only [Signal.extend,ite_eq_right hx.1,ite_eq_right hx.2]

theorem agree (u v : Signal s) (ht : Alternates T) (hc : 2*s ≤ T.card)
    (h : ∀ k ∈ T, u.value k = v.value k) (n : ℕ) : u.value n = v.value n := by
  rw [u.expand (subset_union_left (s₂ := v.sites)),
      v.expand (subset_union_right (s₁ := u.sites))]
  exact sum_congr rfl fun x _ => by rw [identify u v ht hc h x]

/-- The input is the schedule, budget and measured tuple. There is no site list. -/
def predict (s : ℕ) (T : Finset ℕ) (y : T → ℝ) (n : ℕ) : ℝ :=
  if h : ∃ v : Signal s, ∀ k : T, v.value k.val = y k then h.choose.value n else 0

theorem predict_exact (v : Signal s) (ht : Alternates T) (hc : 2*s ≤ T.card)
    (y : T → ℝ) (hy : ∀ k : T, v.value k.val = y k) (n : ℕ) :
    predict s T y n = v.value n := by
  have h : ∃ w : Signal s, ∀ k : T, w.value k.val = y k := ⟨v,hy⟩
  rw [predict,dite_eq_left h]
  exact agree _ _ ht hc (fun k hk => (h.choose_spec ⟨k,hk⟩).trans (hy ⟨k,hk⟩).symm) n

end OrderWindow
end
