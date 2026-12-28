module

public import LogRank.SignedColumns

/-! A restriction on just one party. Each value of its tests
may be certified by a small list of actual input columns. This
includes adaptive decision trees. The other party is unrestricted. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {U : X → Fin m → Bool} {V : Y → Fin m → Bool}
  {T S : Finset Y} {a : Y → Bool} {t : ℕ}

def Full (f : X → Y → Bool) (t : ℕ) :=
  ∀ T : Finset Y, T.card ≤ t → ∀ a : Y → Bool, ∃ x, ∀ i ∈ T, f x i = a i

def Pins (f : X → Y → Bool) (U : X → Fin m → Bool) (k : ℕ) :=
  ∀ x i, ∃ T : Finset Y, T.card ≤ k ∧ ∀ x', (∀ j ∈ T, f x' j = f x j) → U x' i = U x i

def Live (f : X → Y → Bool) (U : X → Fin m → Bool) (T : Finset Y) (a : Y → Bool) (i : Fin m) :=
  ∀ v, ∃ x, (∀ j ∈ T, f x j = a j) ∧ U x i = v

theorem Full.extend_two (h : Full f t) (ht : T.card+2 ≤ t) {y z : Y}
    (hy : y ∉ T) (hz : z ∉ T) (h₀ : y ≠ z) (a : Y → Bool) (b c : Bool) :
    ∃ x, (∀ j ∈ T, f x j = a j) ∧ f x y = b ∧ f x z = c := by
  classical
  let p := fun j => if j = y then b else if j = z then c else a j
  have hb : (insert y (insert z T)).card ≤ t :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right (card_insert_le _ _) 1).trans ht)
  obtain ⟨x,hx⟩ := h _ hb p
  refine ⟨x,fun j hj => ?_,?_,?_⟩
  · have h₁ : j ≠ y := by rintro rfl;contradiction
    have h₂ : j ≠ z := by rintro rfl;contradiction
    rw [hx j (by simp [hj])]
    simp [p,h₁,h₂]
  · rw [hx y (by simp)]
    simp [p]
  rw [hx z (by simp)]
  simp [p,h₀.symm]

theorem separate (hg : Guards f b (together f b U V)) (h : Full f t)
    (ht : T.card+2 ≤ t) {y z : Y} (hy : y ∉ T) (hz : z ∉ T)
    (hv : ∀ i, Live f U T a i → V y i = V z i) : y = z := by
  by_contra hn
  obtain ⟨x,hx,he,hd⟩ := h.extend_two ht hy hz hn a b (!b)
  obtain ⟨u,hu,_,hr⟩ := h.extend_two ht hy hz hn a b b
  let p : Cell f b := ⟨(x,y),he⟩
  let q : Cell f b := ⟨(u,z),hr⟩
  have hc : Compatible (together f b U V) p q := by
    intro i v w hp hq
    by_contra hw
    have hl : Live f U T a i := by
      intro e
      by_cases ht₀ : v = e
      · exact ⟨x,hx,hp.1.trans ht₀⟩
      have hh : w = e := by cases v <;> cases w <;> cases e <;> simp_all
      exact ⟨u,hu,hq.1.trans hh⟩
    exact hw (hp.2.symm.trans ((hv i hl).trans hq.2))
  exact Bool.not_ne_self b (hd.symm.trans (hg p q hc))

end LogRank.Literals
