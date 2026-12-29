import OddLayer

noncomputable section
namespace OddCube
variable {V W : Type}

variable {n : ℕ} {A : V → V} {B : List V → Prop} {C : V → Mark n}

structure Correct (A : V → V) (B : List V → Prop) (C : V → Mark n) : Prop where
  opp : ∀ l, B l → (l.map A).map C = (l.map C).map swap
  fit : ∀ l, B l → Fit (l.map C)

theorem pairStep (h : Correct A B C) (k : ℕ) {l : List V} (hb : B l) :
    turn A (pull C (layer (k+1))) l = delta (pull C (layer k)) l := by
  rw [delta_pull,← step k (h.fit _ hb)]
  unfold turn mix pull
  rw [h.opp _ hb]

theorem makeRoof (h : Correct A B C) (k : ℕ) :
    Roof A B k (pull C (layer (k+1))) := by
  induction k with
  | zero =>
    apply Roof.zero
    intro x hx
    rw [pairStep h _ hx, delta_pull]
    rfl
  | succ k ih =>
    exact .succ _ ih (fun _ hl => pairStep h _ hl)

theorem noMarks {m : ℕ} {C : V → Mark (m+1)}
    (ha : Function.Involutive A) (h : Correct A B C)
    (D : ℕ → List V → Prop) (x : V) (hx : D 0 [x])
    (hd : ∀ i, i ≤ m → ∀ l, D i l → D i (l.map A))
    (hb : ∀ i, i ≤ m+1 → ∀ l, D i l → B l)
    (hs : ∀ i, i ≤ m → ∀ g, Settles (D i) (D (i+1)) g) : False := by
  apply obstruct ha (makeRoof h m) D x hx hd (fun i hi => hb i (by omega)) hs
  intro l hl
  rw [delta_pull]
  exact ceiling (h.fit _ (hb (m+1) le_rfl l hl))

end OddCube
