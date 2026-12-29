import OddMeet

noncomputable section
namespace OddCube
variable {V W : Type}

variable {n : ℕ} {ι : Type}

structure Game (ι : Type) (n : ℕ) where
  threshold : ℝ
  cost : Row n
  test : ι → Row n
  mark : ι → Row n
  cost_even : EvenRow cost
  test_odd : ∀ a, OddRow (test a)
  mark_odd : ∀ a, OddRow (mark a)
  winner : ∀ x ∈ board n, ∃ i, cost i x ≤ threshold
  tight : ∀ x ∈ board n, ∀ i a, test a i x = 0 → cost i x ≤ threshold →
    cost i x = threshold ∧ mark a i x ≠ 0
  distinct : ∀ x ∈ board n, ∀ i a b, cost i x ≤ threshold →
    test a i x = 0 → test b i x = 0 → a = b

abbrev Request (ι : Type) (n : ℕ) := (Fin (n+1) → ι) × (Fin n → Bool)

def positive (p : Request ι n) : Fin (n+1) → Bool := Fin.cases true p.2

def flipIf (b : Bool) (u : ℝ) := if b then u else -u

def Wins (G : Game ι n) (p : Request ι n) (x : Domain n) : Prop :=
  x ∈ board n ∧ ∀ i, G.test (p.1 i) i x = 0 ∧ G.cost i x = G.threshold ∧
    0 < flipIf (positive p i) (G.mark (p.1 i) i x)

theorem realize (G : Game ι n) (p : Request ι n) : ∃ x, Wins G p x := by
  let L : Row n := fun i => G.test (p.1 i) i
  let C : Row n := fun i x => flipIf (positive p i) (G.mark (p.1 i) i x)
  have hl : OddRow L :=
    ⟨fun i => (G.test_odd _).cont i,fun i => (G.test_odd _).odd i⟩
  have hc : OddRow C := by
    constructor
    · intro i
      unfold C flipIf
      cases positive p i
      · exact ((G.mark_odd _).cont i).neg
      · exact (G.mark_odd _).cont i
    · intro i x hx
      unfold C flipIf
      rw [(G.mark_odd _).odd i x hx]
      split <;> rfl
  have ht (x) (hx : x ∈ board n) (i) (hz : L i x = 0) (hd : G.cost i x ≤ G.threshold) :
      G.cost i x = G.threshold ∧ C i x ≠ 0 := by
    obtain ⟨e,h⟩ := G.tight x hx i (p.1 i) hz hd
    refine ⟨e,?_⟩
    unfold C flipIf
    split
    · exact h
    · exact neg_ne_zero.mpr h
  obtain ⟨x,hx,h⟩ := oriented G.cost_even hc hl G.winner ht
  exact ⟨x,hx,h⟩

theorem sameBit {x : ℝ} {a b : Bool} (h : 0 < flipIf a x) (g : 0 < flipIf b x) : a=b := by
  cases a <;> cases b <;> first | rfl | (simp [flipIf] at h g; linarith)

theorem sameRequest {G : Game ι n} {p q : Request ι n} {x : Domain n}
    (h : Wins G p x) (g : Wins G q x) : p=q := by
  have he (i) := G.distinct x h.1 i (p.1 i) (q.1 i) (h.2 i).2.1.le (h.2 i).1 (g.2 i).1
  refine Prod.ext (funext he) ?_
  funext i
  have v := (h.2 i.succ).2.2
  rw [he i.succ] at v
  have t := sameBit v (g.2 i.succ).2.2
  simpa [positive] using t

theorem noOpposite {G : Game ι n} {p q : Request ι n} {x : Domain n}
    (h : Wins G p x) (g : Wins G q (-x)) : False := by
  have e := (g.2 0).1
  rw [(G.test_odd _).odd 0 x h.1,neg_eq_zero] at e
  have he := G.distinct x h.1 0 (p.1 0) (q.1 0) (h.2 0).2.1.le (h.2 0).1 e
  have u := (h.2 0).2.2
  have v := (g.2 0).2.2
  rw [he] at u
  rw [(G.mark_odd _).odd 0 x h.1] at v
  simp [positive,flipIf] at u v
  linarith

end OddCube
