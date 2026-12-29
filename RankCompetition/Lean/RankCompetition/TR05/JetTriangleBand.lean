module

public import RankCompetition.TR05.JetTriangleMenu

/-!
Bound the short-axis interval exactly by reversing the two floor inequalities.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
/-- Consume one integer only for a row list which needs an explicit choice. -/
abbrev Tape := List ℕ
abbrev Step := Tape → Option Tape

def sweep (lo : ℕ) (f : ℕ → Step) : ℕ → Step
  | 0, ws => some ws
  | n+1, ws =>
    match f (lo+n) ws with
    | some tail => sweep lo f n tail
    | none => none

theorem swept {lo n i : ℕ} {f : ℕ → Step} {ws out : Tape}
    (h : sweep lo f n ws = some out) (hi : lo ≤ i) (hu : i < lo+n) :
    ∃ data rest, f i data = some rest := by
  induction n generalizing ws with
  | zero => omega
  | succ n ih =>
    rw [sweep.eq_def] at h
    cases he : f (lo+n) ws with
    | none => simp [he] at h
    | some w =>
      simp only [he] at h
      rcases lt_or_eq_of_le (show i ≤ lo+n by omega) with h'|rfl
      · exact ih h h'
      exact ⟨_,_,he⟩

def top (a b c : ℕ) := a*b*c/(a+b+c-2)

def cardTest (a b q x y c : ℕ) (ws : Tape) : Option Tape :=
  let r := top a b c
  let s := r % c
  if smooth a b c q r s x y || rare a b c r then some ws
  else match ws with
    | [] => none
    | k::tail => if prescribed a b c q r s k then some tail else none

def loCut (a b q : ℕ) := max (b+2-a) (a*b/(q+1)+3-(a+b))
def final (a b q : ℕ) := min a (a*b/q+2-(a+b))

def band (q x y : ℕ) :=
  let a := 2*q+x
  let b := 2*q+y
  let lo := loCut a b q
  sweep lo (cardTest a b q x y) (final a b q+1-lo)

def endY (q x : ℕ) := if q<30 then 2*q+2*x-2 else 34
def endX (q : ℕ) := if q<30 then q+2 else 11

def stage (q x : ℕ) := sweep (x+1) (band q x) (endY q x-x)
def groups (q : ℕ) := sweep 0 (stage q) (endX q+1)

def Covered (lo hi : ℕ) :=
  ∀ q, lo ≤ q → q < hi → ∀ a b c x y s,
    Sizes a b c q (top a b c) x y s → x ≤ endX q → y ≤ endY q x →
    Choice a b c (top a b c)

theorem Sizes.divisor (D : Sizes a b c q r x y s) :
    q*(a+b+c-2) ≤ a*b := by
  apply Nat.le_of_mul_le_mul_right _ (by have := D.pos;omega : 0<c)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ D.lo).trans D.budget

theorem Sizes.limits (D : Sizes a b c q r x y s) :
    loCut a b q ≤ c ∧ c ≤ final a b q := by
  have ho := D.order
  have hw := D.width
  have hc := D.pos
  have hq := D.large
  have hl := (Nat.div_lt_iff_lt_mul (show 0<q+1 by omega)).mpr
    (show a*b < (a+b+c-2)*(q+1) by rw [mul_comm _ (q+1)];exact D.floor)
  have hu := (Nat.le_div_iff_mul_le (show 0<q by omega)).mpr
    (show (a+b+c-2)*q ≤ a*b by rw [mul_comm];exact D.divisor)
  unfold loCut final
  omega

theorem Sizes.card_ok (D : Sizes a b c q (top a b c) x y s) {ws out : Tape}
    (h : cardTest a b q x y c ws = some out) : Choice a b c (top a b c) := by
  have he : top a b c % c = s := by
    rw [D.sum,Nat.mul_add_mod,Nat.mod_eq_of_lt D.rem]
  simp only [cardTest,he] at h
  split at h
  · next hx => exact (Bool.or_eq_true_iff.mp hx).elim D.smooth_ok rare_ok
  cases ws
  · contradiction
  next k ts =>
    dsimp only at h
    split at h
    · next hk => exact D.fixed hk
    contradiction

theorem check {lo n : ℕ} {ws : Tape}
    (h : sweep lo groups n ws = some []) : Covered lo (lo+n) := by
  intro q hq ht a b c x y s D hx hy
  obtain ⟨ws₁,d₁,h₁⟩ := swept h hq ht
  obtain ⟨ws₂,d₂,h₂⟩ := swept (f:=stage q) (lo:=0) (n:=endX q+1) h₁
    (Nat.zero_le x) (by omega)
  have hxy := D.xy
  obtain ⟨ws₃,d₃,h₃⟩ := swept (f:=band q x) (lo:=x+1) (n:=endY q x-x) h₂
    (show x+1≤y by omega) (by omega)
  unfold band at h₃
  rw [← D.first,← D.second] at h₃
  obtain ⟨hl,hu⟩ := D.limits
  obtain ⟨ws₄,d₄,h₄⟩ := swept h₃ hl (by omega)
  exact D.card_ok h₄

theorem Covered.join {l m n : ℕ} (h : Covered l m) (g : Covered m n) : Covered l n :=
  fun q hq ht => (lt_or_ge q m).elim (h q hq) (fun he => g q he ht)

theorem Sizes.a_bound (D : Sizes a b c q r x y s) : a < 3*(q+1) := by
  have ho := D.order
  have hl := D.lt
  apply Nat.lt_of_mul_lt_mul_right (a:=b)
  have h := Nat.mul_le_mul_left (q+1) (show a+b+c-2 ≤ 3*b by omega)
  nlinarith only [h,D.floor]

theorem Sizes.medium (D : Sizes a b c q (top a b c) x y s)
    (tab : Covered 2 240) (hq : q < 240) : Choice a b c (top a b c) := by
  have ha := D.first
  have hb := D.second
  have hxy := D.xy
  have he := D.width
  have ho := D.order
  have hc := D.pos
  have hl := D.a_bound
  have hh := D.length
  have hx := D.large
  by_cases ht : q<30
  · apply tab q hx hq _ _ _ _ _ _ D
    · rw [endX,ite_eq_left ht];omega
    rw [endY,ite_eq_left ht];omega
  by_cases hx' : 12 ≤ x
  · exact ordinary (D.narrow (L:=9) (by omega) (by omega) (by omega) (by omega))
  by_cases hy : y ≤ 34
  · apply tab q hx hq _ _ _ _ _ _ D
    · rw [endX,ite_eq_right ht];omega
    rw [endY,ite_eq_right ht];omega
  apply ordinary
  right
  apply D.wave (by omega)
  · have := Nat.mul_le_mul_left (q-2) (show 28 ≤ q-2 by omega)
    rw [sq]
    omega
  let t := Nat.sqrt (a+b-2)
  have hh' : t*t ≤ a+b-2 := Nat.sqrt_le _
  by_contra! hv
  have hu : 33≤t ∧ y≤t+2 := by unfold t;omega
  have := Nat.mul_le_mul_left t hu.1
  omega

end RankCompetition.TR05.Jet.Triangle
