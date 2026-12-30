import OneFactor.Ternary

namespace OneFactor

def good (l : Nat) : Prop :=
  ∀ j : Nat, 0 < j → j < l → 6*j ≠ l ∧ 2*j ≠ l ∧ 6*j ≠ 5*l

def bit (m : Int) : Prop := m = 0 ∨ m = 1

def sumProfile (l : Nat) (m : Nat → Int) : Prop :=
  (∀ j, 0 < j → j < l → m (l-j) = -m j) ∧
  (∀ j, 0 < j → j+1 < l →
    -2 ≤ m (j+1)-m j-m 1 ∧ m (j+1)-m j-m 1 ≤ 2)

theorem cluster (l : Nat) (m : Nat → Int)
    (s : sumProfile l m)
    (endpoints : ∀ j, 0 < j → 6*j < l → m j=1 ∨ m j= -1)
    (j : Nat) (p : 0 < j) (q : 6*j < l) : m j = m 1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases z : j = 0
    · subst j
      rfl
    have ht := s.2 j (by omega) (by omega)
    have hj := ih (by omega) (by omega)
    have hk := endpoints (j+1) p q
    have hl := endpoints 1 (by omega) (by omega)
    omega

theorem shape (l j : Nat) (h : good l) (p : 0 < j) (q : j < l)
    (a b : Int) (ha : bit a) (hb : bit b)
    (w : a-b = carry l j) :
    (6*j < l → a+b-1=1 ∨ a+b-1= -1) ∧
    (l ≤ 6*j → 6*j ≤ 5*l → a+b-1=0) ∧
    (a+b-1 = sign l j → 2*b-1 = triple l j) := by
  obtain ⟨r,t,u⟩ := h j p q
  have hh := pattern l j (by omega) (by omega) (by omega) (by omega)
  unfold bit at ha hb
  unfold sign at *
  grind

theorem select_line (l : Nat) (_hl : 5 ≤ l) (h : good l)
    (m a b : Nat → Int) (s : sumProfile l m)
    (bits : ∀ j, 0 < j → j < l →
        bit (a j) ∧ bit (b j) ∧ m j = a j + b j - 1 ∧ a j - b j = carry l j) :
    (∀ j, 0 < j → j < l → 2*b j-1 = triple l j) ∨
    (∀ j, 0 < j → j < l → 2*a j-1 = -triple l j) := by
  have both (j : Nat) (p : 0 < j) (q : j < l) :
      (6*j < l → m j=1 ∨ m j= -1) ∧
      (l ≤ 6*j → 6*j ≤ 5*l → m j=0) := by
    obtain ⟨A,B,M,D⟩ := bits j p q
    have H := shape l j h p q (a j) (b j) A B D
    rw [M]
    exact ⟨H.1,H.2.1⟩
  have ends (j : Nat) (p : 0 < j) (q : 6*j < l) : m j=1 ∨ m j= -1 :=
    (both j p (by omega)).1 q
  have whole (j : Nat) (p : 0 < j) (q : j < l) :
      (m 1 ≠ 1 → m j = sign l j) ∧ (m 1 = 1 → m j = -sign l j) := by
    unfold sign
    by_cases r : 6*j < l
    · have H := cluster l m s ends j p r
      have J := ends j p r
      split <;> omega
    by_cases t : 5*l < 6*j
    · have H := cluster l m s ends (l-j) (by omega) (by omega)
      have J := ends (l-j) (by omega) (by omega)
      have A := s.1 j p q
      split <;> first | omega | (split <;> omega)
    have k := (both j p q).2 (by omega) (by omega)
    split <;> first | omega | (split <;> omega)
  by_cases r : m 1 = 1
  · right
    intro j p q
    obtain ⟨A,B,M,D⟩ := bits j p q
    obtain ⟨_,z,w⟩ := h j p q
    have W := (whole j p q).2 r
    have T := (pattern l j (by omega) (by omega) (by omega) (by omega)).1
    omega
  · left
    intro j p q
    obtain ⟨A,B,M,D⟩ := bits j p q
    have W := (whole j p q).1 r
    exact (shape l j h p q (a j) (b j) A B D).2.2 (by omega)

def witnessed (l j : Nat) (D : Int) : Prop :=
   ∃ (y U : Int) (ds : List Int),
     2*y < l ∧ -(l:Int) < 2*y ∧ (l:Int) ∣ 3*(j:Int)-y ∧ 0 < U ∧
     l*U = 3^(ds.length+1)-1 ∧
     eval (ds++[D]) = U*centered l j ∧ eval (D::ds) = U*y

theorem one_factor (l : Nat) (hl : 5 ≤ l) (h : good l)
    (m a b : Nat → Int) (s : sumProfile l m)
    (bits : ∀ j, 0 < j → j < l →
        bit (a j) ∧ bit (b j) ∧ m j = a j + b j - 1 ∧ witnessed l j (a j - b j)) :
    (∀ j, 0 < j → j < l → 2*b j-1 = triple l j) ∨
    (∀ j, 0 < j → j < l → 2*a j-1 = -triple l j) := by
  apply select_line l hl h m a b s
  intro j p q
  obtain ⟨A,B,M,y,U,ds,l1,l2,l3,v,w,before,after⟩ := bits j p q
  refine ⟨A,B,M,?_⟩
  obtain ⟨p1,p2,p3⟩ := h j p q
  exact balanced_digit l j y _ U ds (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) l1 l2 l3 v w before after

end OneFactor
