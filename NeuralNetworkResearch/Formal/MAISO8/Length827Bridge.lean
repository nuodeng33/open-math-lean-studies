import MAISO8.Length827Grid
import MAISO8.Length827Trap

/-!
Link the actual inclusive grid sums and individual tie masks to the
homogeneous arithmetic certificate for LENGTH-827 (3).
Arguments of grid functions are in (coin, price) order.
-/
namespace Length827Bridge
open Length827Grid Length827Trap

abbrev Mask := Nat → Nat → Bool
def Tie (c p : Nat) :=
  1 ≤ c ∧ c ≤ 827 ∧ p ≤ 827 ∧ c ≠ p ∧ height c p = 0

/-- 12H times the transverse form (p+1/H,c-g/H), H=255, g=5/12. -/
def gate (c p : Nat) (w : Vec) :=
  (12*255*(p:Int)+12)*w.x + (12*255*(c:Int)-5)*w.y

def Weak (m : Mask) (w : Vec) : Prop :=
  ∀ c p, Tie c p →
    (m c p = true → 0 ≤ gate c p w) ∧ (m c p = false → gate c p w ≤ 0)

def onTie (m : Mask) (i : Nat) := m (12*i) (255+5*i)

theorem gate_eq (i : Nat) (w : Vec) :
    gate (12*i) (255+5*i) w = val (cut i) w := by
  simp only [gate, val, cut, Int.natCast_add, Int.natCast_mul]
  grind

theorem prefix_guard {m : Mask} {b : Bool} {w : Vec}
    (h : InRegion b w) (adm : Weak m w) :
    ∃ j, Guard w j ∧ ∀ i, 1 ≤ i → i ≤ 68 → (onTie m i = true ↔ i ≤ j) := by
  apply mask_prefix h
  intro i hi hu
  have aux := adm _ _ ((tie_iff ..).mpr ⟨i,hi,hu,rfl,rfl⟩)
  rw [gate_eq] at aux
  exact aux

/-- Unweighted signed contributions omitted by m. All ties have c < 827. -/
def skipped (f : Field) (m : Mask) : Nat → Int
  | 0 => 0
  | i+1 =>
    let c := 12*(i+1)
    let p := 255+5*(i+1)
    skipped f m i + (if m c p then 0 else term f c (if c < p then -1 else 1) p)

private theorem increment (u v : Int) (i : Nat) :
    unsignedSum u v (↑(i+1 : Nat)) = unsignedSum u v i + (u+v*(i+1 : Int)) := by
  have e : ((i:Int)+1)*(i+1+1 : Int) = (i:Int)*(i+1)+2*((i:Int)+1) := by grind
  have q : (((i:Int)+1)*(i+1+1 : Int))/2 = (i:Int)*(i+1)/2 + ((i:Int)+1) := by omega
  simp only [unsignedSum, Int.natCast_add, Int.natCast_one, q]
  grind

private theorem signed_increment (u v : Int) (i : Nat) :
    signedSum u v (i+1) = signedSum u v i +
      (if 12*(i+1) < 255+5*(i+1) then -1 else 1)*(u+v*(i+1 : Int)) := by
  unfold signedSum
  simp only [tie_sign]
  rw [increment]
  split
  · rw [Int.min_eq_left (show (↑(i+1 : Nat) : Int) ≤ 36 by omega), Int.min_eq_left (show (↑(i : Nat) : Int) ≤ 36 by omega),
      increment]
    omega
  · rw [Int.min_eq_right (show 36 ≤ (↑(i+1 : Nat) : Int) by omega), Int.min_eq_right (show 36 ≤ (↑(i : Nat) : Int) by omega)]
    omega

private theorem omitted {m : Mask} {j : Nat} (hj : j ≤ 68)
    (hm : ∀ i, 1 ≤ i → i ≤ 68 → (onTie m i = true ↔ i ≤ j))
    (f : Field) (u v : Int)
    (coord : ∀ (i : Nat) (y : Int), term f (12*i) y (255+5*i) = y*(u+v*i)) :
    skipped f m 68 = signedSum u v 68 - signedSum u v j := by
  suffices aux : ∀ n, n ≤ 68 →
      skipped f m n = signedSum u v n - signedSum u v (min n j) by
    simpa only [Nat.min_eq_right hj] using aux 68 (by decide)
  intro n hn
  induction n with
  | zero => simp [skipped]
  | succ n ih =>
    rw [skipped, ih (by omega)]
    unfold onTie at hm
    simp only [hm (n+1) (by omega) hn]
    split
    · rw [Nat.min_eq_left (show n ≤ j by omega), Nat.min_eq_left (show n+1 ≤ j by omega)]
      omega
    · rw [Nat.min_eq_right (show j ≤ n by omega), Nat.min_eq_right (show j ≤ n+1 by omega),
        coord, signed_increment]
      simp only [Int.natCast_add, Int.natCast_one]
      omega

/-- q₀ = qNum/qDen = 1 - (1691/5000)/(12*827).
The signed translations below use 10⁶ times the w units, with
common denominator D*827²; no division or rounding. -/
def qDen : Int := 5000*12*827
def qNum : Int := qDen-1691

def translation (m : Mask) (f : Field) :=
  qDen*1000000*12*(weighted f - D*skipped f m 68)

def forward (m : Mask) := (translation m .price, translation m .coin)

theorem shift_eq {m : Mask} {j : Nat} (hj : j ≤ 68)
    (hm : ∀ i, 1 ≤ i → i ≤ 68 → (onTie m i = true ↔ i ≤ j)) :
    forward m = offset j := by
  have a := omitted hj hm .price 255 5 (by
    intro i y; simp [term])
  have b := omitted hj hm .coin 0 12 (by
    intro i y; simp [term])
  unfold forward translation
  rw [a, b, ← numerators.1, ← numerators.2]
  rfl

def full : Mask := fun _ _ => true

theorem full_eq : forward full = offset 68 := by
  apply shift_eq (by decide)
  intro i _ hi
  exact ⟨fun _ => hi, fun _ => rfl⟩

def move (d : Int × Int) (w : Vec) : Vec :=
  ⟨qDen*D*827^2*w.x+d.1*w.z, qDen*D*827^2*w.y+d.2*w.z, qNum*D*827^2*w.z⟩

theorem move_eq (d : Int × Int) (w : Vec) : move d w = step d w := by rfl

def firstStep (m : Mask) (w : Vec) := move (forward m) w
def secondStep (u : Vec) := move (-(forward full).1, -(forward full).2) u

/-- All masks on actual tied grid sites, with both choices admitted
at zero, transfer into the opposite polygon under the grid-defined map.
The middle signs justify the full negative mask. -/
theorem transfer {m : Mask} {b : Bool} {w : Vec}
    (h : InRegion b w) (adm : Weak m w) :
    let u := firstStep m w
    let v := secondStep u
    0 < u.z ∧ 0 < u.x ∧ 0 < u.y ∧
    (∀ c p, Tie c p → 0 < gate c p u) ∧
    InRegion (!b) v ∧ Strict (region (!b)) v ∧
    ∀ a ∈ region (!b), Margin (slack b) a v := by
  obtain ⟨j, hj, hm⟩ := prefix_guard h adm
  have e : firstStep m w = middle w j := by
    rw [firstStep, shift_eq hj.1 hm, move_eq]
    rfl
  have f : secondStep (middle w j) = image w j := by
    rw [secondStep, full_eq, move_eq]
    rfl
  dsimp only
  rw [e, f]
  obtain ⟨hz,hx,hy,allOn,res⟩ := trap h hj
  refine ⟨hz,hx,hy,?_,res⟩
  intro c p tie
  obtain ⟨i,hl,hu,rfl,rfl⟩ := (tie_iff c p).mp tie
  rw [gate_eq]
  exact allOn i hl hu

theorem weak_exists (w : Vec) : ∃ m, Weak m w := by
  refine ⟨fun c p => decide (0 < gate c p w), ?_⟩
  intro c p _
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem forced_full {m n : Mask} {b : Bool} {w : Vec}
    (h : InRegion b w) (adm : Weak m w) (neg : Weak n (firstStep m w)) :
    ∀ c p, Tie c p → n c p = true := by
  intro c p tie
  have pos := (transfer h adm).2.2.2.1 c p tie
  cases e : n c p with
  | true => rfl
  | false => exact False.elim (Int.not_lt.mpr ((neg c p tie).2 e) pos)

#print axioms weak_exists
#print axioms forced_full
#print axioms prefix_guard
#print axioms shift_eq
#print axioms full_eq
#print axioms move_eq
#print axioms transfer

end Length827Bridge
