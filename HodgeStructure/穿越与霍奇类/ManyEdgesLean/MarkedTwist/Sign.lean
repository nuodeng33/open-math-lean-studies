namespace MarkedTwist

def shift (h x y : Int) : Prop :=
   0 < x ∧ x < 2*h ∧ 0 < y ∧ y < 2*h ∧ (y = x+h ∨ x = y+h)

def doubles (h x : Int) : Int := if x < h then 2*x else 2*x-2*h

theorem one_shift (h x y : Int) (a : shift h x y) :
    x+y = h+doubles h x ∧ 0 < doubles h x ∧ doubles h x < 2*h := by
  unfold doubles shift at *
  split <;> omega

def total (f : Int × Int → Int) : List (Int × Int) → Int
  | [] => 0
  | p::ps => f p + total f ps

theorem displacement (h : Int) (ps : List (Int × Int))
    (hs : ∀ p ∈ ps, shift h p.1 p.2) :
    -(h*ps.length) ≤ total Prod.fst ps - total Prod.snd ps ∧
    total Prod.fst ps - total Prod.snd ps ≤ h*ps.length := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    have h' := hs p (by simp)
    unfold shift at h'
    have ih' := ih (fun q hq => hs q (by simp [hq]))
    simp only [total, List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    omega

theorem twice (h : Int) (ps : List (Int × Int))
    (hs : ∀ p ∈ ps, shift h p.1 p.2) :
    total Prod.fst ps + total Prod.snd ps =
    h*ps.length + total (fun p => doubles h p.1) ps := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    have h' := (one_shift h p.1 p.2 (hs p (by simp))).1
    have ih' := ih (fun q hq => hs q (by simp [hq]))
    simp only [total, List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    omega

theorem no_pure_flip (h : Int) (ps : List (Int × Int))
    (hs : ∀ p ∈ ps, shift h p.1 p.2) (hp : 0 < h) (hn : 5 ≤ ps.length)
    (hodge :
      total Prod.fst ps = total Prod.snd ps ∨
      (total Prod.fst ps = 2*h ∧ total Prod.snd ps = 2*h*(ps.length-1:Int)) ∨
      (total Prod.snd ps = 2*h ∧ total Prod.fst ps = 2*h*(ps.length-1:Int))) :
    total Prod.fst ps = total Prod.snd ps := by
  have diff := displacement h ps hs
  have gap := Int.mul_lt_mul_of_pos_left (show (4:Int)<ps.length by omega) hp
  grind

theorem rank_two (h : Int) (ps : List (Int × Int))
    (hs : ∀ p ∈ ps, shift h p.1 p.2) (hp : 0 < h) (hn : ps.length = 4)
    (a b c : Int)
    (ha : total Prod.fst ps = (a+2)*(2*h))
    (hb : total Prod.snd ps = (b+2)*(2*h))
    (hc : total (fun p => doubles h p.1) ps = (c+2)*(2*h))
    (bound : -1 ≤ c ∧ c ≤ 1) (equal : a=b ∨ a= -b) : a = -b := by
  have d := twice h ps hs
  rw [hn] at d
  have e : c=a+b := by
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hp)
    grind
  omega

end MarkedTwist
