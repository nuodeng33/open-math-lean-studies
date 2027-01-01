import DegreeLiftCentre

namespace DegreeLift

def weight (d : Nat) : List Nat → Int
  | [] => 0
  | a :: xs => wt d a + weight d xs

theorem tuple_centre {d : Nat} (hd : 0 < d) (m : Nat) (xs : List Nat) :
    (tuple d xs).eval (centre (d*m)) = (m : Int)*weight d xs := by
  induction xs with
  | nil => simp [tuple,weight]
  | cons a xs ih =>
    rw [tuple,eval_add,centre_lift _ _ hd,ih,weight,Int.mul_add]

theorem weight_sum (d : Nat) (xs : List Nat) :
    weight d xs = 2*(xs.sum:Int) - xs.length*(d:Int) := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih =>
    rw [weight,ih]
    simp only [wt,List.sum_cons,List.length_cons,Int.natCast_add]
    grind only

theorem hodge_periodic {x} (h : Span HodgeGen x) : Periodic x := by
  refine periodic_span ?_ h
  intro _ h
  obtain ⟨d,xs,⟨hd,_,hv,hx⟩,rfl⟩ := h
  have hm : xs.map (fun a => 1*a%d) = xs := by
    have hu : ∀ a ∈ xs, 1*a%d = id a :=
      fun a ha => by rw [Nat.one_mul,Nat.mod_eq_of_lt (hv a ha).2]; rfl
    rw [List.map_congr_left hu,List.map_id]
  have hs := hx 1 (Nat.coprime_one_right d)
  rw [hm] at hs
  refine ⟨d,by omega,fun m => ⟨0,?_⟩⟩
  rw [tuple_centre (by omega),weight_sum]
  have h' : 2*(xs.sum:Int) - xs.length*(d:Int) = 0 := by omega
  rw [h']
  simp

theorem periodic_difference {x y : Word} (h : Periodic x) (h' : Periodic (x-y)) :
    Periodic y := by
  have hn : Periodic (-(x-y)) := by
    obtain ⟨d,hd,he⟩ := h'
    refine ⟨d,hd,?_⟩
    intro m
    obtain ⟨k,hk⟩ := he m
    exact ⟨-k,by rw [eval_neg,hk]; grind only⟩
  have he : x + (-(x-y)) = y := eval_ext (by intro f; simp only [eval_add,eval_neg,eval_sub]; omega)
  exact he ▸ periodic_add h hn

theorem periodic_multiple {d : Nat} {xs ys}
    (hd : 0 < d) (h : Periodic (tuple d xs - tuple d ys)) :
    ∃ c : Int, weight d xs - weight d ys = 2*(d:Int)*c := by
  obtain ⟨m,hm,he⟩ := h
  obtain ⟨c,hc⟩ := he d
  rw [Nat.mul_comm m d,eval_sub,tuple_centre hd,tuple_centre hd] at hc
  refine ⟨c,Int.eq_of_mul_eq_mul_left (a := (m:Int)) (by omega) ?_⟩
  rw [Int.mul_sub,hc]
  grind only

private theorem bounded_multiple {d : Nat} (hd : 0 < d) (w : Int)
    (h : ∃ c : Int, w = 2*(d:Int)*c)
    (hl : -(2*(d:Int)) < w) (hu : w < 2*(d:Int)) : w = 0 := by
  obtain ⟨c,rfl⟩ := h
  have hp : (0:Int) ≤ 2*(d:Int) := by omega
  by_cases hc : c = 0
  · simp [hc]
  rcases (show c ≤ -1 ∨ 1 ≤ c by omega) with h'|h'
  · have hm := Int.mul_le_mul_of_nonneg_left h' hp
    simp at hm
    omega
  · have hm := Int.mul_le_mul_of_nonneg_left h' hp
    simp at hm
    omega

private theorem weight_bounds {d : Nat} {xs : List Nat} (h : Valid d xs) :
    weight d xs + xs.length*(d:Int) ≥ (xs.length:Int) ∧
    weight d xs + (xs.length:Int) ≤ xs.length*(d:Int) := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih =>
    have ha := h a (by simp)
    have h' := ih (fun b hb => h b (by simp [hb]))
    rw [weight]
    simp only [wt,List.length_cons,Int.natCast_add,Int.add_mul]
    omega

theorem short_weight {d : Nat} {xs ys : List Nat} (hd : 0 < d)
    (hx : Valid d xs) (hy : Valid d ys)
    (hs : xs.length + ys.length < 3)
    (h : Periodic (tuple d xs - tuple d ys)) : weight d xs = weight d ys := by
  have hb : ((xs.length : Int) + ys.length)*(d:Int) ≤ 2*(d:Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  rw [Int.add_mul] at hb
  have h₁ := weight_bounds hx
  have h₂ := weight_bounds hy
  by_cases hh : xs.length + ys.length = 0
  · have hx' : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy' : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs ys
    rfl
  have hv := bounded_multiple hd _ (periodic_multiple hd h) (by omega) (by omega)
  omega

private theorem one_half {d a : Nat} (ha : 0 < a) (he : 2*a=d) :
    Span LinearGen (letter d a) := by
  subst d
  exact .gen (.half ha)

private theorem one_pair {d a b : Nat} (ha : 0 < a) (hb : 0 < b) (he : a+b=d) :
    Span LinearGen (letter d a + letter d b) := by
  have h : b = d-a := by omega
  rw [h]
  exact .gen (.pair ha (by omega))

private theorem short_cases {xs : List Nat} (h : xs.length < 3) :
    xs=[] ∨ (∃ a, xs=[a]) ∨ ∃ a b, xs=[a,b] := by
  cases xs with
  | nil => exact .inl rfl
  | cons a xs =>
    cases xs with
    | nil => exact .inr (.inl ⟨a,rfl⟩)
    | cons b xs =>
      have : xs = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons,List.length_cons] at h; omega)
      subst xs
      exact .inr (.inr ⟨a,b,rfl⟩)

private theorem short_zero {d : Nat} {xs ys : List Nat} (hx : Valid d xs)
    (hy : Valid d ys) (hs : xs.length + ys.length < 3)
    (hw : weight d xs = weight d ys) :
    Span LinearGen (tuple d xs - tuple d ys) := by
  rcases short_cases (xs := xs) (by omega) with rfl | ⟨a,rfl⟩ | ⟨a,b,rfl⟩ <;>
    rcases short_cases (xs := ys) (by omega) with rfl | ⟨c,rfl⟩ | ⟨c,e,rfl⟩ <;>
    simp [weight,wt,Valid] at hx hy hw hs
  · exact (show tuple d [] - tuple d [] = 0 from rfl) ▸ (Span.zero (seed:=LinearGen))
  · have he : tuple d [] - tuple d [c] = -(letter d c) :=
      eval_ext (by intro f; simp [tuple])
    rw [he]
    exact .neg (one_half hy.1 (by omega))
  · have he : tuple d [] - tuple d [c,e] = -(letter d c + letter d e) :=
      eval_ext (by intro f; simp [tuple])
    rw [he]
    exact .neg (one_pair hy.1.1 hy.2.1 (by omega))
  · have he : tuple d [a] - tuple d [] = letter d a :=
      eval_ext (by intro f; simp [tuple])
    rw [he]
    exact one_half hx.1 (by omega)
  · have he : a=c := by omega
    subst c
    have h : tuple d [a] - tuple d [a] = 0 :=
      eval_ext (by intro f; simp)
    rw [h]
    exact .zero
  · have he : tuple d [a,b] - tuple d [] = letter d a + letter d b :=
      eval_ext (by intro f; simp [tuple])
    rw [he]
    exact one_pair hx.1.1 hx.2.1 (by omega)

theorem short_linear {d : Nat} {xs ys : List Nat} (hd : 0 < d)
    (hx : Valid d xs) (hy : Valid d ys)
    (hs : xs.length + ys.length < 3)
    (h : Periodic (tuple d xs - tuple d ys)) :
    LinearAt d (tuple d xs - tuple d ys) :=
  ⟨⟨xs,ys,hx,hy,rfl⟩, short_zero hx hy hs (short_weight hd hx hy hs h)⟩

private theorem valid_append {d : Nat} {xs ys : List Nat} (hx : Valid d xs)
    (hy : Valid d ys) : Valid d (xs++ys) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hx t) (hy t)

theorem in_level_add {d : Nat} {x y : Word} (hx : InLevel d x) (hy : InLevel d y) :
    InLevel d (x+y) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  obtain ⟨c,e,hc,he,rfl⟩ := hy
  refine ⟨a++c,b++e,valid_append ha hc,valid_append hb he,?_⟩
  apply eval_ext
  intro f
  rw [tuple_append,tuple_append]
  simp only [eval_add,eval_sub]
  omega

theorem of_short_at {d r : Nat} {x : Word}
    (hd : 1 < d) (hx : HodgeAt d x) (hr : r<3)
    (h : HasRep d (UsualAt d) x r) : UsualAt d x := by
  obtain ⟨u,v,hu,hv,hz,rfl⟩ := h
  have hm := periodic_difference (hodge_periodic hx.2) (periodic_usual (usual_at_any hz))
  have hl := short_linear (by omega : 0 < d) hu hv hr hm
  obtain ⟨a,b,ha,hb,he⟩ := hz
  refine ⟨a+(tuple d u - tuple d v),b,
    ⟨in_level_add ha.1 hl.1,.add ha.2 hl.2⟩,hb,?_⟩
  apply eval_ext
  intro f
  have h := congrArg (fun w => w.eval f) he
  simp only [eval_sub,eval_add] at h ⊢
  omega

theorem has_rep_self {d : Nat} {x} (h : InLevel d x) :
    ∃ r, HasRep d (UsualAt d) x r := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  refine ⟨_,u,v,hu,hv,?_,rfl⟩
  refine ⟨0,0,⟨?_,Span.zero⟩,Span.zero,?_⟩
  · exact ⟨[],[],by simp [Valid], by simp [Valid],rfl⟩
  · exact eval_ext (by intro f; simp)

theorem general_lower {d : Nat} {x : Word} (hd : 1 < d)
    (hx : HodgeAt d x) (hne : ¬ UsualAt d x) : 3 ≤ levelLength d x := by
  have hs := (minimum_spec (has_rep_self hx.1)).1
  exact Nat.le_of_not_gt (fun h => hne (of_short_at hd hx h hs))

theorem alpha_level_exact (k : Nat) (hk : 0 < k) : levelLength (k*12) alpha = 3 :=
  Nat.le_antisymm (alpha_le_three k hk)
    (general_lower (by omega) (alpha_hodge k hk) (alpha_exceptional _))

theorem alpha_lift_exact : liftedLength alpha = 3 := by
  have e : ∃ r d, 1 < d ∧ HasRep d UsualAny alpha r :=
    ⟨3,12,by decide,alpha_lift_three⟩
  have h := (minimum_spec (P := fun r => ∃ d, 1 < d ∧ HasRep d UsualAny alpha r) e).1
  apply Nat.le_antisymm alpha_lift_le_three
  apply Nat.le_of_not_gt
  intro hlt
  obtain ⟨d,hd,u,v,hu,hv,hz,he⟩ := h

  change u.length + v.length = liftedLength alpha at he
  have hp := periodic_difference (hodge_periodic (alpha_hodge 1 (by decide)).2)
    (periodic_usual hz)
  have hl := pass_linear (short_linear (by omega : 0 < d) hu hv (by omega) hp).2
  have hs := pass_usual_any hz
  rw [Pass,eval_sub,alpha_odd] at hs
  rw [Pass] at hl
  omega

def exceptionalMinimum (d : Nat) :=
  fun n => ∃ x, HodgeAt d x ∧ ¬ UsualAt d x ∧ levelLength d x = n

theorem exact_min_on_multiples {d : Nat} (hd : 1 < d) (hm : 12 ∣ d) :
    minimum (exceptionalMinimum d) = 3 := by
  obtain ⟨k,rfl⟩ := hm
  rw [Nat.mul_comm 12 k] at hd ⊢
  have hk : 0 < k := by omega
  have hx : exceptionalMinimum (k*12) 3 :=
    ⟨alpha,alpha_hodge k hk,alpha_exceptional _,alpha_level_exact k hk⟩
  have hs := minimum_spec (P := exceptionalMinimum (k*12)) ⟨3,hx⟩
  obtain ⟨x,h,hne,he⟩ := hs.1
  apply Nat.le_antisymm (hs.2 3 hx)
  rw [← he]
  exact general_lower hd h hne

end DegreeLift
