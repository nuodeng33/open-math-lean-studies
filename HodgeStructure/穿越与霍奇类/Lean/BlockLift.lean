import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Ring.Abs

/-! A finite model of the two possible families of graphs in each pair.
The geometric identification of the allowed generators is separate. -/
namespace BlockLift

abbrev Side := Fin 5 × Bool
abbrev Cell := Side × Side
abbrev Part := Sum (Fin 5) Bool

def line : Part → Side → ℤ
  | .inl i, s => if i = s.1 then 1 else 0
  | .inr b, s => if b = s.2 then 1 else 0

def rect (p q : Part) (c : Cell) := line p c.1 * line q c.2

def good (c : Cell) : ℤ :=
  rect (.inl 0) (.inr false) c + rect (.inr false) (.inl 0) c +
  rect (.inr true) (.inr true) c

def extra (c : Cell) : ℤ := rect (.inl 0) (.inl 0) c
def table (c : Cell) : ℤ := good c - extra c

def face (s : Side) := s.1.val < 2
instance (s : Side) : Decidable (face s) := inferInstanceAs (Decidable (s.1.val < 2))
def price (c : Cell) : ℤ :=
  if face c.1 ∧ face c.2 then 4 * table c - 2 else 1

def sides : List Side := [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true),
  (3,false),(3,true),(4,false),(4,true)]
def cells := sides.flatMap fun x => sides.map fun y => (x,y)

def fee (w f : Cell → ℤ) : ℤ := (cells.map fun c => w c * f c).sum

set_option maxHeartbeats 3000000 in
theorem listed : cells.Nodup ∧ ∀ c : Cell, c ∈ cells := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem binary : ∀ c : Cell, table c = 0 ∨ table c = 1 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem prices : fee 1 good = 45 ∧ fee 1 extra = 4 ∧ fee 1 table = 41 ∧
    fee price table = 49 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem block_test : ∀ p q : Part, -fee 1 (rect p q) ≤ fee price (rect p q) ∧
    fee price (rect p q) ≤ fee 1 (rect p q) := by decide +kernel

theorem fee_linear (w f g : Cell → ℤ) (a b : ℤ) :
    fee w (fun z => a*f z + b*g z) = a*fee w f + b*fee w g := by
  unfold fee
  generalize cells = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

def Config : ℕ → Type
  | 0 => Unit
  | n + 1 => Cell × Config n

def prepend {n : ℕ} (f : Cell → ℤ) (g : Config n → ℤ) : Config (n+1) → ℤ :=
  fun z => f z.1 * g z.2

def system : (n : ℕ) → Config n → ℤ
  | 0 => fun _ => 1
  | n+1 => prepend table (system n)

def score (w : Cell → ℤ) : (n : ℕ) → (Config n → ℤ) → ℤ
  | 0, f => f ()
  | n+1, f => fee w (fun c => score w n (fun t => f (c,t)))

theorem score_linear (w : Cell → ℤ) (a b : ℤ) (n : ℕ) (f g : Config n → ℤ) :
    score w n (fun z => a*f z + b*g z) = a*score w n f + b*score w n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [score]
    have h (c : Cell) : score w n (fun t => a*f (c,t) + b*g (c,t)) =
        a*score w n (fun t => f (c,t)) + b*score w n (fun t => g (c,t)) :=
      ih (fun t => f (c,t)) (fun t => g (c,t))
    simp_rw [h]
    exact fee_linear _ _ _ _ _

theorem score_smul (w : Cell → ℤ) (a : ℤ) {n : ℕ} (f : Config n → ℤ) :
    score w n (fun z => a*f z) = a*score w n f := by
  simpa using score_linear w a 0 n f f

theorem score_add (w : Cell → ℤ) {n : ℕ} (f g : Config n → ℤ) :
    score w n (f+g) = score w n f + score w n g := by
  simpa [Pi.add_def] using score_linear w 1 1 n f g

theorem score_zero (w : Cell → ℤ) (n : ℕ) : score w n 0 = 0 := by
  simpa [Pi.zero_def] using score_smul w 0 (system n)

theorem score_prepend (w f : Cell → ℤ) {n : ℕ} (g : Config n → ℤ) :
    score w (n+1) (prepend f g) = fee w f * score w n g := by
  simp only [score, prepend]
  have h (c : Cell) : score w n (fun t => f c * g t) = f c * score w n g :=
    score_smul w (f c) g
  simp_rw [h]
  have e := fee_linear w f f (score w n g) 0
  simp only [zero_mul, add_zero] at e
  rw [mul_comm (fee w f)]
  convert e using 2
  funext c
  ring

theorem scores (w : Cell → ℤ) (n : ℕ) :
    score w n (system n) = fee w table ^ n := by
  induction n with
  | zero => simp [system, score]
  | succ n ih => rw [system, score_prepend, ih, pow_succ']

inductive Allowed : (n : ℕ) → (Config n → ℤ) → Prop where
  | empty (n : ℕ) : Allowed n 0
  | unit : Allowed 0 (fun _ => 1)
  | combine {n : ℕ} {u v : Config n → ℤ} :
      Allowed n u → Allowed n v → Allowed n (u+v)
  | block {n : ℕ} {u : Config n → ℤ} (p q : Part) :
      Allowed n u → Allowed (n+1) (prepend (rect p q) u)

theorem dual {n : ℕ} {f : Config n → ℤ} (hf : Allowed n f) :
    |score price n f| ≤ score 1 n f := by
  induction hf with
  | empty n => simp [score_zero]
  | unit => simp [score]
  | combine _ _ hu hv =>
    rw [score_add, score_add]
    exact (abs_add_le _ _).trans (add_le_add hu hv)
  | block p q h ih =>
    rw [score_prepend, score_prepend, abs_mul]
    exact mul_le_mul (abs_le.mpr (block_test p q)) ih (abs_nonneg _)
      ((abs_nonneg _).trans (abs_le.mpr (block_test p q)))

theorem lower {n : ℕ} {g : Config n → ℤ}
    (hg : Allowed n g) (hs : Allowed n (system n + g)) :
    49^n ≤ 41^n + 2*score 1 n g := by
  have u := (abs_le.mp (dual hg)).1
  have v := (abs_le.mp (dual hs)).2
  rw [score_add, score_add, scores, scores, prices.2.2.1, prices.2.2.2] at v
  linarith

theorem step_good {n : ℕ} {g : Config n → ℤ} (hg : Allowed n g) :
    Allowed (n+1) (prepend good g) := by
  have e : prepend good g =
      (prepend (rect (.inl 0) (.inr false)) g +
       prepend (rect (.inr false) (.inl 0)) g) +
       prepend (rect (.inr true) (.inr true)) g := by
    funext z
    simp only [Pi.add_apply, prepend, good, add_mul]
  rw [e]
  exact .combine (.combine (.block _ _ hg) (.block _ _ hg)) (.block _ _ hg)

theorem step_extra {n : ℕ} {g : Config n → ℤ} (hg : Allowed n g) :
    Allowed (n+1) (prepend extra g) :=
  .block (.inl 0) (.inl 0) hg

theorem realized (n : ℕ) : ∃ p q : Config n → ℤ,
    Allowed n p ∧ Allowed n q ∧ system n + q = p ∧
    score 1 n p + score 1 n q = 49^n := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, 0, .unit, .empty 0, ?_, ?_⟩
    · rw [add_zero]; rfl
    · change (1 : ℤ) + 0 = 49^0
      norm_num
  | succ n ih =>
    obtain ⟨u,v,hu,hv,e,h⟩ := ih
    refine ⟨prepend good u + prepend extra v, prepend extra u + prepend good v,
      .combine (step_good hu) (step_extra hv), .combine (step_extra hu) (step_good hv),
      ?_, ?_⟩
    · funext z
      have he := congrFun e z.2
      change system n z.2 + v z.2 = u z.2 at he
      simp only [system, Pi.add_apply, prepend, table]
      rw [← he]
      ring
    · rw [score_add, score_add, score_prepend, score_prepend, score_prepend,
        score_prepend, prices.1, prices.2.1, pow_succ', ← h]
      ring

theorem minimum (n : ℕ) : ∃ g : Config n → ℤ,
    Allowed n g ∧ Allowed n (system n + g) ∧
    2*score 1 n g = 49^n-41^n ∧
    ∀ f : Config n → ℤ, Allowed n f → Allowed n (system n + f) →
      score 1 n g ≤ score 1 n f := by
  obtain ⟨u,g,hu,hg,e,h⟩ := realized n
  rw [← e] at hu h
  rw [score_add, scores, prices.2.2.1] at h
  refine ⟨g,hg,hu,?_,?_⟩
  · linarith
  · intro f hf hsf
    have b := lower hf hsf
    linarith

theorem positive_multiple {n : ℕ} (hn : 0 < n) (a : ℤ) (ha : 0 < a) :
    ¬ Allowed n (fun z => a*system n z) := by
  intro h
  have t := (abs_le.mp (dual h)).2
  rw [score_smul, score_smul, scores, scores, prices.2.2.1, prices.2.2.2] at t
  exact (not_le.mpr (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ (show (41:ℤ) < 49 by decide) (by decide) hn.ne') ha)) t

def pieces (s : Side) : List Part :=
  if s.1 = 0 then
    if s.2 then [.inl 1, .inl 2, .inl 3, .inl 4] else [.inr false]
  else if s.2 then [.inr true] else [.inl 0]

set_option maxHeartbeats 2000000 in
theorem all_slices : ∀ u v : Side,
    table (u,v) = ((pieces u).map (fun q => line q v)).sum ∧
    table (v,u) = ((pieces u).map (fun q => line q v)).sum := by decide +kernel

theorem first_price : ∃ g : Config 1 → ℤ, Allowed 1 g ∧ Allowed 1 (system 1 + g) ∧
    score 1 1 g = 4 ∧
    ∀ f : Config 1 → ℤ, Allowed 1 f → Allowed 1 (system 1 + f) → 4 ≤ score 1 1 f := by
  obtain ⟨g,hg,hs,he,h⟩ := minimum 1
  have a : score 1 1 g = 4 := by norm_num at he; omega
  exact ⟨g,hg,hs,a,by rw [← a]; exact h⟩

theorem ordinary_total (n : ℕ) : score 1 n (system n) = 41^n := by
  rw [scores, prices.2.2.1]

/-- In a single pair the positive row/column decomposition needs no denominators. -/
def OnePair (z : Side → ℤ) : Prop :=
  ∃ a : Fin 5 → ℤ, ∃ b : Bool → ℤ, (∀ x, 0 ≤ a x) ∧ (∀ e, 0 ≤ b e) ∧
    ∀ x e, z (x,e) = a x + b e

theorem pair_iff (z : Side → ℤ) :
    OnePair z ↔ (∀ s, 0 ≤ z s) ∧ ∃ d, ∀ x, z (x,false) - z (x,true) = d := by
  constructor
  · rintro ⟨a,b,ha,hb,h⟩
    constructor
    · rintro ⟨x,e⟩
      rw [h]
      exact add_nonneg (ha x) (hb e)
    · refine ⟨b false - b true, fun x => ?_⟩
      rw [h,h]
      ring
  · rintro ⟨hz,d,hd⟩
    by_cases h : 0 ≤ d
    · refine ⟨fun x => z (x,true), fun e => if e then 0 else d,
        fun x => hz _, ?_, ?_⟩
      · intro e; cases e <;> simp [h]
      · intro x e
        have e1 := hd x
        cases e <;> simp
        omega
    · refine ⟨fun x => z (x,false), fun e => if e then -d else 0,
        fun x => hz _, ?_, ?_⟩
      · intro e
        cases e <;> simp
        omega
      · intro x e
        have e1 := hd x
        cases e <;> simp
        omega

theorem fifth_price : ∃ g : Config 5 → ℤ, Allowed 5 g ∧ Allowed 5 (system 5 + g) ∧
    score 1 5 g = 83309524 ∧
    ∀ f : Config 5 → ℤ, Allowed 5 f → Allowed 5 (system 5 + f) → 83309524 ≤ score 1 5 f := by
  obtain ⟨g,hg,hs,he,h⟩ := minimum 5
  have a : score 1 5 g = 83309524 := by norm_num at he; omega
  exact ⟨g,hg,hs,a,by rw [← a]; exact h⟩

end BlockLift
