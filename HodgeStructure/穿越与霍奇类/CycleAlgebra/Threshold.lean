import Std

/-!
Critical growth for integral costs. The geometric hypotheses in notes 157–160
are represented separately by Lower, Abundant and the density criterion.
Dens can express Zariski density in a fixed base, restricted to samples in a
given ball. There is no monotonicity assumption on the weight function.
-/
namespace Cycle.Threshold

universe u
variable {S : Type u}

def Upward (Dens : (S → Prop) → Prop) : Prop :=
  ∀ {p q : S → Prop}, Dens p → (∀ s, p s → q s) → Dens q

def Bounded (Dens : (S → Prop) → Prop) (Hit : S → Nat → Nat → Prop) : Prop :=
  ∃ A B : Nat, Dens (fun s => ∃ a d, Hit s a d ∧ a ≤ A ∧ d ≤ B)

def Weighted (Dens : (S → Prop) → Prop) (Hit : S → Nat → Nat → Prop)
    (w : Nat → Nat) : Prop :=
  ∃ B : Nat, Dens (fun s => ∃ a d, Hit s a d ∧ d ≤ B * w a)

def Lower (Hit : S → Nat → Nat → Prop) (m : Nat) : Prop :=
  ∃ C : Nat, ∀ s a d, Hit s a d → a ^ (m+1) ≤ C * d ^ m

def Abundant (Dens : (S → Prop) → Prop) (Hit : S → Nat → Nat → Prop)
    (m : Nat) : Prop :=
  ∃ C : Nat, Dens (fun s => ∃ A, ∀ a ≥ A, ∃ d, Hit s a d ∧ d ^ m ≤ C * a ^ (m+1))

def Small (w : Nat → Nat) (m : Nat) : Prop :=
  ∀ K : Nat, ∃ A, ∀ a ≥ A, K * w a ^ m < a ^ (m+1)

def envelope (w : Nat → Nat) : Nat → Nat
  | 0 => w 0
  | n + 1 => max (envelope w n) (w (n+1))

theorem envelope_le (w : Nat → Nat) {a A : Nat} (h : a ≤ A) :
    w a ≤ envelope w A := by
  induction A with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha, envelope]
    exact Nat.le_refl _
  | succ A ih =>
    rw [envelope]
    by_cases h' : a = A+1
    · exact h' ▸ Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

variable {Dens : (S → Prop) → Prop} {Hit : S → Nat → Nat → Prop}
         {w : Nat → Nat} {m : Nat}

theorem dense_of_bounded (up : Upward Dens) (pos : ∀ a, 0 < w a)
    (h : Bounded Dens Hit) : Weighted Dens Hit w := by
  obtain ⟨_,B,h⟩ := h
  refine ⟨B,up h ?_⟩
  rintro s ⟨a,d,hit,_,hd⟩
  exact ⟨a,d,hit,Nat.le_trans hd (Nat.le_mul_of_pos_right B (pos a))⟩

theorem tight_of_small (up : Upward Dens) (low : Lower Hit m)
    (sm : Small w m) (h : Weighted Dens Hit w) : Bounded Dens Hit := by
  obtain ⟨C,hl⟩ := low
  obtain ⟨B,h⟩ := h
  obtain ⟨A,ha⟩ := sm (C * B ^ m)
  refine ⟨A,B * envelope w A,up h ?_⟩
  rintro s ⟨a,d,hit,hd⟩
  have h₁ := Nat.le_trans (hl s a d hit) (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hd m))
  rw [Nat.mul_pow, ← Nat.mul_assoc] at h₁
  have h₂ : a ≤ A := by
    apply Classical.byContradiction
    intro h'
    exact Nat.not_lt.mpr h₁ (ha a (by omega))
  exact ⟨a,d,hit,h₂,Nat.le_trans hd (Nat.mul_le_mul_left B (envelope_le w h₂))⟩

theorem dense_of_large (up : Upward Dens) (hm : m ≠ 0) (ab : Abundant Dens Hit m)
    (big : ¬ Small w m) : Weighted Dens Hit w := by
  obtain ⟨C,hbulk⟩ := ab
  obtain ⟨K,hK⟩ := Classical.not_forall.mp big
  refine ⟨C*K,up hbulk ?_⟩
  rintro s ⟨A,hA⟩
  have hA' : ¬ ∀ a ≥ A, K * w a ^ m < a ^ (m+1) := fun h => hK ⟨A,h⟩
  obtain ⟨a,ha⟩ := Classical.not_forall.mp hA'
  obtain ⟨h₀,h₁⟩ := Classical.not_forall.mp ha
  obtain ⟨d,hit,hd⟩ := hA a h₀
  refine ⟨a,d,hit,(Nat.pow_le_pow_iff_left hm).mp ?_⟩
  rw [Nat.mul_pow]
  have h₂ := Nat.le_trans hd (Nat.mul_le_mul_left C (Nat.not_lt.mp h₁))
  rw [← Nat.mul_assoc] at h₂
  exact Nat.le_trans h₂ (Nat.mul_le_mul_right _ (Nat.le_self_pow hm _))

theorem dichotomy (up : Upward Dens) (hm : m ≠ 0)
    (low : Lower Hit m) (ab : Abundant Dens Hit m) (pos : ∀ a, 0 < w a) :
    Weighted Dens Hit w ↔ (Small w m → Bounded Dens Hit) := by
  constructor
  · exact fun h sm => tight_of_small up low sm h
  · intro h
    by_cases sm : Small w m
    · exact dense_of_bounded up pos (h sm)
    · exact dense_of_large up hm ab sm

theorem detector {Global : Prop} (criterion : Bounded Dens Hit ↔ Global)
    (up : Upward Dens) (hm : m ≠ 0)
    (low : Lower Hit m) (ab : Abundant Dens Hit m) (pos : ∀ a, 0 < w a) :
    Weighted Dens Hit w ↔ (Small w m → Global) := by
  rw [dichotomy up hm low ab pos, criterion]

theorem primitive (up : Upward Dens) (low : Lower Hit 41) (ab : Abundant Dens Hit 41)
    (none : ¬ Bounded Dens Hit) (pos : ∀ a, 0 < w a) :
    Weighted Dens Hit w ↔ ¬ Small w 41 := by
  rw [dichotomy up (by decide : 41 ≠ 0) low ab pos]
  constructor
  · exact fun imp sm => none (imp sm)
  · exact fun h sm => False.elim (h sm)

#print axioms envelope_le
#print axioms dense_of_bounded
#print axioms tight_of_small
#print axioms dense_of_large
#print axioms dichotomy
#print axioms detector
#print axioms primitive

end Cycle.Threshold
