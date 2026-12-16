import Std

/-!
LENGTH-827 §3, in homogeneous integer coordinates.
P = (x,y,z), z > 0, represents (x,y)/(10^6 z). A face (a,b,c)
requires a*x + b*y + c*z ≥ 0. No rounding of either image.
-/
namespace Length827Trap

structure Vec where
  x : Int
  y : Int
  z : Int

def val (h p : Vec) := h.x*p.x + h.y*p.y + h.z*p.z
def Inside (hs : List Vec) (p : Vec) := ∀ h ∈ hs, 0 ≤ val h p
def Strict (hs : List Vec) (p : Vec) := ∀ h ∈ hs, 0 < val h p

def det (a b : Vec) := a.x*b.y - a.y*b.x

/-- Cramer's rule gives a positive rescaling of g as a nonnegative
combination of two source constraints plus a strictly positive constant. -/
def pairOK (a b g : Vec) : Bool :=
  decide (0 < det a b) && decide (0 ≤ det g b) && decide (0 ≤ det a g) &&
  decide (det g b * a.z + det a g * b.z < det a b * g.z)

theorem pair_sound (a b g p : Vec) (hp : 0 < p.z) (ha : 0 ≤ val a p)
    (hb : 0 ≤ val b p) (ok : pairOK a b g = true) : 0 < val g p := by
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hd, he⟩, hf⟩, hc⟩ := ok
  apply Int.pos_of_mul_pos_right _ hd
  have id : det a b * val g p = (det g b * val a p + det a g * val b p) +
      (det a b * g.z - (det g b * a.z + det a g * b.z))*p.z := by
    unfold det val
    grind
  rw [id]
  exact Int.add_pos_of_nonneg_of_pos
    (Int.add_nonneg (Int.mul_nonneg he ha) (Int.mul_nonneg hf hb))
    (Int.mul_pos (by omega) hp)

/-- Each certificate entry is 17*i+j for two face indices.
The checker rejects a missing goal or out-of-range index. -/
def verify (hs : List Vec) : List Vec → List Nat → Bool
  | [], [] => true
  | g :: gs, k :: ks =>
    match hs[k/17]?, hs[k%17]? with
    | some a, some b => pairOK a b g && verify hs gs ks
    | _, _ => false
  | _, _ => false

theorem sound {hs gs : List Vec} {p : Vec} {ks : List Nat}
    (hp : 0 < p.z) (hi : Inside hs p) (ok : verify hs gs ks = true) :
    Strict gs p := by
  induction gs generalizing ks with
  | nil => simp [Strict]
  | cons g gs ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      rw [verify] at ok
      split at ok
      · rename_i a b ea eb
        obtain ⟨h, t⟩ := (Bool.and_eq_true ..).mp ok
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hm
        · exact pair_sound a b _ p hp (hi _ (List.mem_of_getElem? ea))
            (hi _ (List.mem_of_getElem? eb)) h
        · exact ih t f hm
      · contradiction

def edge (a b : Int × Int) : Vec :=
  ⟨a.2-b.2, b.1-a.1, a.1*b.2-a.2*b.1⟩

def faces (vs : List (Int × Int)) := vs.zipWith edge (vs.drop 1 ++ vs.take 1)

def opposite (a : Vec) : Vec := ⟨-a.x,-a.y,-a.z⟩
theorem val_opp (a p : Vec) : val (opposite a) p = -val a p := by
  simp [opposite, val, Int.neg_mul]
  omega

def X : Vec := ⟨1,0,0⟩
def Y : Vec := ⟨0,1,0⟩

/-- One-based tie i has p = 255+5i, c = 12i. Multiply Z by 3060. -/
def cut (i : Nat) : Vec :=
  ⟨3060*(255+5*(i:Int))+12,3060*12*(i:Int)-5,0⟩

/-- Prefix sums over indices 1..i with the first 36 signs negative. -/
def unsignedSum (u v i : Int) := u*i + v*(i*(i+1)/2)
def signedSum (u v : Int) (i : Nat) :=
  unsignedSum u v i - 2*unsignedSum u v (min i 36)

def s : Int := 49620000*308947*827^2
def t : Int := 49618309*308947*827^2

/-- Full weighted gradient minus the omitted signed suffix.
Inputs are the two unweighted inclusive sums U,V and top sum 227*(713,827). -/
def shift (total top u v : Int) (j : Nat) :=
  49620000*1000000*12*(total*308947 + 762055129*227*top -
    308947*(signedSum u v 68 - signedSum u v j))

def offset (j : Nat) : Int × Int :=
  (shift (-148241532) 713 255 5 j, shift (-55317283) 827 0 12 j)
def back : Int × Int := (-(offset 68).1, -(offset 68).2)

def step (d : Int × Int) (p : Vec) : Vec :=
  ⟨s*p.x+d.1*p.z,s*p.y+d.2*p.z,t*p.z⟩
def pull (d : Int × Int) (h : Vec) : Vec :=
  ⟨s*h.x,s*h.y,t*h.z+h.x*d.1+h.y*d.2⟩

theorem pull_ok (d : Int × Int) (h p : Vec) :
    val (pull d h) p = val h (step d p) := by
  simp only [val, step, pull]
  grind

def shrink (r : Nat) (a : Vec) : Vec :=
  ⟨10000*a.x,10000*a.y,10000*a.z-(r:Int)*↑(a.x.natAbs+a.y.natAbs)⟩

def cell (hs : List Vec) (j : Nat) := hs ++ [cut j, opposite (cut (j+1))]
def goals (gs : List Vec) (r j : Nat) :=
  (X :: Y :: gs.map (fun a => pull back (shrink r a))).map (pull (offset j))

def verifyRows (hs gs : List Vec) (r lo : Nat) (rows : List (List Nat)) :=
  (rows.zipIdx lo).all fun row => verify (cell hs row.2) (goals gs r row.2) row.1

/- Vertices from verify_o8_length_827.py. To reproduce each row, for each
   goal in order take the first k in 0..288 passing pairOK on faces k/17,
   k%17 of cell. For bounds use limits and the original 15 faces. -/
def poly0 : List (Int × Int) := [ (10608, -152333),
    (14501, -157019),
    (46561, -154712),
    (53604, -152024),
    (58551, -147958),
    (62441, -144380),
    (65018, -139338),
    (56276, -126406),
    (49030, -125243),
    (42955, -126414),
    (37517, -129058),
    (31996, -132901),
    (25850, -137737),
    (20794, -142190),
    (15707, -147037) ]
def bounds0 : List Nat := [170, 23, 153, 24, 40]
def rows0 : List (List Nat) := [
   [117, 1, 153, 153, 1, 1, 1, 16, 16, 16, 280, 280, 281, 128, 95, 99, 151],
   [117, 1, 221, 255, 1, 1, 1, 33, 33, 16, 280, 281, 281, 145, 112, 99, 151],
   [117, 1, 255, 256, 256, 256, 256, 19, 33, 33, 281, 281, 281, 281, 112, 99, 151],
   [117, 1, 255, 256, 256, 256, 256, 19, 33, 33, 282, 281, 281, 281, 112, 99, 151],
   [117, 1, 117, 256, 256, 256, 256, 19, 33, 33, 281, 282, 281, 281, 112, 99, 151],
   [117, 1, 117, 256, 256, 256, 256, 19, 33, 33, 33, 281, 281, 281, 129, 99, 151],
   [117, 1, 134, 256, 256, 256, 256, 19, 50, 50, 50, 280, 281, 281, 146, 151, 151],
   [117, 1, 134, 256, 257, 257, 257, 257, 37, 50, 33, 279, 280, 145, 168, 151, 151],
   [117, 1, 134, 256, 258, 258, 258, 257, 37, 50, 33, 279, 109, 145, 151, 151, 151],
   [117, 1, 134, 256, 258, 258, 258, 258, 37, 50, 33, 23, 92, 128, 134, 134, 134],
   [117, 1, 134, 256, 259, 259, 258, 258, 37, 40, 33, 23, 58, 128, 134, 134, 134],
   [117, 1, 117, 255, 260, 260, 258, 258, 258, 40, 23, 23, 41, 111, 117, 117, 117] ]
def poly1 : List (Int × Int) := [ (77633, -109610),
    (79394, -119444),
    (82790, -126872),
    (85733, -128633),
    (89247, -130505),
    (90020, -130733),
    (91829, -130333),
    (95189, -129027),
    (95203, -128978),
    (88695, -104800),
    (87761, -103233),
    (86658, -102760),
    (82997, -103668),
    (80124, -105113),
    (78724, -106555) ]
def bounds1 : List Nat := [19, 163, 136, 130, 153]
def rows1 : List (List Nat) := [
   [136, 5, 2, 5, 6, 50, 50, 67, 50, 272, 272, 272, 272, 149, 132, 132, 150],
   [136, 5, 2, 5, 6, 101, 101, 101, 50, 272, 272, 272, 272, 183, 149, 132, 167],
   [136, 5, 2, 5, 6, 118, 118, 58, 50, 272, 286, 286, 285, 200, 149, 132, 184],
   [136, 5, 2, 22, 91, 109, 92, 24, 50, 147, 283, 285, 285, 200, 149, 132, 184],
   [136, 5, 2, 263, 263, 92, 92, 7, 50, 147, 130, 131, 217, 217, 183, 149, 201],
   [136, 5, 2, 263, 263, 92, 75, 7, 50, 130, 130, 131, 200, 219, 219, 200, 202],
   [136, 5, 19, 263, 263, 92, 41, 7, 50, 130, 130, 131, 200, 202, 219, 219, 202],
   [136, 5, 257, 263, 263, 92, 41, 7, 50, 130, 113, 131, 166, 202, 202, 202, 202],
   [136, 5, 257, 263, 263, 92, 41, 7, 50, 130, 113, 131, 149, 185, 202, 202, 202] ]
set_option maxHeartbeats 1600000 in
theorem check0 : verifyRows (faces poly0) (faces poly1) 39949 1 rows0 = true := by
  decide +kernel
set_option maxHeartbeats 1600000 in
theorem check1 : verifyRows (faces poly1) (faces poly0) 72485 19 rows1 = true := by
  decide +kernel

def region (b : Bool) := faces (if b then poly1 else poly0)
def first (b : Bool) : Nat := if b then 19 else 1
def last (b : Bool) : Nat := if b then 27 else 12
def slack (b : Bool) : Nat := if b then 72485 else 39949
def rows (b : Bool) := if b then rows1 else rows0
def limits (b : Bool) : List Vec :=
  [cut (first b), opposite (cut (last b+1)), X, ⟨-5,-12,0⟩,
   if b then ⟨1,0,-70000⟩ else ⟨-1,0,70000⟩]

def InRegion (b : Bool) (p : Vec) := 0 < p.z ∧ Inside (region b) p

theorem position {b : Bool} {p : Vec} (h : InRegion b p) :
    0 < val (cut (first b)) p ∧ val (cut (last b+1)) p < 0 ∧
    0 < p.x ∧ 5*p.x+12*p.y < 0 ∧
    (if b then 70000*p.z < p.x else p.x < 70000*p.z) := by
  have ok : verify (region b) (limits b) (if b then bounds1 else bounds0) = true := by
    cases b <;> decide +kernel
  have s := sound h.1 h.2 ok
  simp only [Strict, limits, List.mem_cons, List.not_mem_nil, or_false] at s
  have a := s _ (.inl rfl)
  have d := s _ (.inr (.inl rfl))
  have e := s _ (.inr (.inr (.inl rfl)))
  have f := s _ (.inr (.inr (.inr (.inl rfl))))
  have g := s _ (.inr (.inr (.inr (.inr rfl))))
  rw [val_opp] at d
  refine ⟨a, by omega, ?_⟩
  cases b <;> simp [X, val] at e f g ⊢ <;> omega

theorem decreasing {b : Bool} {p : Vec} (h : InRegion b p) {i k : Nat}
    (lt : i < k) : val (cut k) p < val (cut i) p := by
  have eq : val (cut k) p - val (cut i) p =
      3060*((k:Int)-i)*(5*p.x+12*p.y) := by
    simp only [cut, val]
    grind
  have := Int.mul_neg_of_pos_of_neg
    (Int.mul_pos (by decide : (0:Int)<3060) (show 0 < (k:Int)-i by omega))
    (position h).2.2.2.1
  omega

/-- Both possibilities are allowed on a zero tie. -/
def Guard (p : Vec) (j : Nat) : Prop :=
  j ≤ 68 ∧ ∀ i : Nat, 1 ≤ i → i ≤ 68 →
    (i ≤ j → 0 ≤ val (cut i) p) ∧ (j < i → val (cut i) p ≤ 0)

theorem guard_exists {b : Bool} {p : Vec} (h : InRegion b p) :
    ∃ j, Guard p j := by
  suffices aux : ∀ n : Nat, ∃ j, j ≤ n ∧ ∀ i : Nat, 1 ≤ i → i ≤ n →
      (i ≤ j → 0 ≤ val (cut i) p) ∧ (j < i → val (cut i) p ≤ 0) from aux 68
  intro n
  induction n with
  | zero => exact ⟨0, by omega, by intros; omega⟩
  | succ n ih =>
    by_cases pos : 0 ≤ val (cut (n+1)) p
    · refine ⟨n+1, by omega, ?_⟩
      intro i hi hn
      by_cases e : i = n+1
      · subst i; omega
      · have := decreasing h (show i < n+1 by omega)
        omega
    · obtain ⟨j, hj, hh⟩ := ih
      refine ⟨j, by omega, ?_⟩
      intro i hi hn
      by_cases e : i = n+1
      · subst i; omega
      · exact hh i hi (by omega)

theorem in_range {b : Bool} {p : Vec} {j : Nat} (h : InRegion b p) (g : Guard p j) :
    first b ≤ j ∧ j ≤ last b := by
  have c : 1 ≤ first b ∧ first b ≤ 68 ∧ 1 ≤ last b+1 ∧ last b+1 ≤ 68 := by
    cases b <;> decide
  have := (g.2 _ c.1 c.2.1).2
  have := (g.2 _ c.2.2.1 c.2.2.2).1
  obtain ⟨pos, neg, _⟩ := position h
  omega

theorem row_ok {b : Bool} {j : Nat} (r : first b ≤ j ∧ j ≤ last b) :
    ∃ ks, verify (cell (region b) j) (goals (region (!b)) (slack b) j) ks = true := by
  have ok : verifyRows (region b) (region (!b)) (slack b) (first b) (rows b) = true := by
    cases b
    · exact check0
    · exact check1
  have len : first b + (rows b).length = last b + 1 := by cases b <;> decide
  have lt : j - first b < ((rows b).zipIdx (first b)).length := by
    rw [List.length_zipIdx]
    omega
  have hv := List.all_eq_true.mp ok _ (List.getElem_mem lt)
  rw [List.getElem_zipIdx] at hv
  simp only [Nat.add_sub_of_le r.1] at hv
  exact ⟨_, hv⟩


def middle (p : Vec) (j : Nat) := step (offset j) p
def image (p : Vec) (j : Nat) := step back (middle p j)

theorem z_pos {p : Vec} (h : 0 < p.z) (d : Int × Int) : 0 < (step d p).z :=
  Int.mul_pos (by decide +kernel : 0 < t) h

def Margin (r : Nat) (a p : Vec) : Prop :=
  (r:Int) * ↑(a.x.natAbs+a.y.natAbs) * p.z < 10000 * val a p

private theorem margin_ok {a p : Vec} {r : Nat} (h : 0 < val (shrink r a) p) :
    Margin r a p := by
  have eq : val (shrink r a) p =
      10000*val a p - (r:Int)*↑(a.x.natAbs+a.y.natAbs)*p.z := by
    simp only [val, shrink]
    grind
  unfold Margin
  omega

/-- Closed guard cells transfer strictly, with all ties positive at the
middle step. For each target edge the certified sup-norm margin in the
original w units exceeds slack(b) / 10^10. -/
theorem trap {b : Bool} {p : Vec} {j : Nat} (h : InRegion b p) (g : Guard p j) :
    0 < (middle p j).z ∧ 0 < (middle p j).x ∧ 0 < (middle p j).y ∧
    (∀ i : Nat, 1 ≤ i → i ≤ 68 → 0 < val (cut i) (middle p j)) ∧
    InRegion (!b) (image p j) ∧ Strict (region (!b)) (image p j) ∧
    ∀ a ∈ region (!b), Margin (slack b) a (image p j) := by
  have r := in_range h g
  have bounds : 1 ≤ first b ∧ last b < 68 := by cases b <;> decide
  have hp : Inside (cell (region b) j) p := by
    intro a ha
    rcases List.mem_append.mp ha with hm | hm
    · exact h.2 a hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact (g.2 j (by omega) g.1).1 (by omega)
      · rw [val_opp]
        have := (g.2 (j+1) (by omega) (by omega)).2 (by omega)
        omega
  obtain ⟨_, ok⟩ := row_ok r
  have passed := sound h.1 hp ok
  have result (a : Vec) (ha : a ∈ X :: Y :: (region (!b)).map
      (fun f => pull back (shrink (slack b) f))) : 0 < val a (middle p j) := by
    rw [middle, ← pull_ok]
    exact passed _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hx : 0 < (middle p j).x := by simpa [X,val] using result X (by simp)
  have hy : 0 < (middle p j).y := by simpa [Y,val] using result Y (by simp)
  have hz : 0 < (middle p j).z := z_pos h.1 _
  have wz : 0 < (image p j).z := z_pos hz _
  have margin (a : Vec) (ha : a ∈ region (!b)) : Margin (slack b) a (image p j) := by
    apply margin_ok
    rw [image, ← pull_ok]
    exact result _ (.tail _ (.tail _ (List.mem_map.mpr ⟨a,ha,rfl⟩)))
  have strict : Strict (region (!b)) (image p j) := by
    intro a ha
    have hm := margin a ha
    unfold Margin at hm
    have := Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg (slack b))
      (Int.natCast_nonneg (a.x.natAbs+a.y.natAbs))) (Int.le_of_lt wz)
    omega
  refine ⟨hz,hx,hy,?_,⟨wz,fun a ha => Int.le_of_lt (strict a ha)⟩,strict,margin⟩
  intro i hi _
  simp only [val, cut, Int.zero_mul, Int.add_zero]
  exact Int.add_pos (Int.mul_pos (by omega) hx) (Int.mul_pos (by omega) hy)

theorem disjoint (p : Vec) : ¬(InRegion false p ∧ InRegion true p) := by
  rintro ⟨a,b⟩
  exact Int.lt_asymm (position a).2.2.2.2 (position b).2.2.2.2

/-- Every listed vertex satisfies all its directed edge constraints.
Two explicit strictly interior points rule out vacuity. -/
theorem vertices (b : Bool) :
    ∀ v ∈ (if b then poly1 else poly0), InRegion b ⟨v.1,v.2,1⟩ := by
  have h : (if b then poly1 else poly0).all (fun v => (region b).all
      (fun a => decide (0 ≤ val a ⟨v.1,v.2,1⟩))) = true := by
    cases b <;> decide +kernel
  intro v hv
  refine ⟨by exact (by decide : (0:Int)<1), ?_⟩
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h v hv) a ha)

theorem interior (b : Bool) : ∃ p, 0 < p.z ∧ Strict (region b) p := by
  let p : Vec := if b then ⟨86000,-115000,1⟩ else ⟨40000,-141000,1⟩
  have h : (region b).all (fun a => decide (0 < val a p)) = true := by
    unfold p
    cases b <;> decide +kernel
  exact ⟨p, by unfold p; cases b <;> decide,
    fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)⟩

/-- An arbitrary weak assignment to all 68 ties is already a prefix.
In particular no weak mask at a cut is discarded by using Guard. -/
theorem mask_prefix {b : Bool} {p : Vec} (h : InRegion b p) (m : Nat → Bool)
    (weak : ∀ i, 1 ≤ i → i ≤ 68 →
      (m i = true → 0 ≤ val (cut i) p) ∧ (m i = false → val (cut i) p ≤ 0)) :
    ∃ j, Guard p j ∧ ∀ i, 1 ≤ i → i ≤ 68 → (m i = true ↔ i ≤ j) := by
  have aux (n : Nat) (hn : n ≤ 68) :
      ∃ j, j ≤ n ∧ ∀ i, 1 ≤ i → i ≤ n → (m i = true ↔ i ≤ j) := by
    induction n with
    | zero => exact ⟨0, by omega, by intros; omega⟩
    | succ n ih =>
      cases e : m (n+1) with
      | false =>
        obtain ⟨j, hj, ih'⟩ := ih (by omega)
        refine ⟨j, by omega, ?_⟩
        intro i hi hin
        by_cases eq : i = n+1
        · subst i
          simp [e, show ¬n+1 ≤ j by omega]
        · exact ih' i hi (by omega)
      | true =>
        refine ⟨n+1, by omega, ?_⟩
        intro i hi hin
        refine ⟨fun _ => hin, fun _ => ?_⟩
        by_cases eq : i = n+1
        · exact eq.symm ▸ e
        cases f : m i with
        | true => rfl
        | false =>
          have hn1 := (weak _ (by omega) hn).1 e
          have hi1 := (weak i hi (by omega)).2 f
          have lt := decreasing h (show i < n+1 by omega)
          omega
  obtain ⟨j, hj, words⟩ := aux 68 (by omega)
  refine ⟨j, ⟨hj, ?_⟩, words⟩
  intro i hi hin
  refine ⟨fun inside => (weak i hi hin).1 ((words i hi hin).mpr inside), ?_⟩
  intro outside
  apply (weak i hi hin).2
  cases e : m i with
  | false => rfl
  | true =>
    have := (words i hi hin).mp e
    omega

#print axioms mask_prefix
#print axioms vertices
#print axioms interior
#print axioms disjoint
#print axioms decreasing
#print axioms guard_exists
#print axioms in_range
#print axioms trap

end Length827Trap
