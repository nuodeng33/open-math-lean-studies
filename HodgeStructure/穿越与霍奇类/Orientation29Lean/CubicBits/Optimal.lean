import CubicBits.Readings

namespace CubicBits

def parity (v : Nat) : Nat :=
  let a := v ^^^ (v >>> 8)
  let b := a ^^^ (a >>> 4)
  let c := b ^^^ (b >>> 2)
  (c ^^^ (c >>> 1)) &&& 1

def test (p w : Nat) := parity (p &&& w)

def invariant (p : Nat) : Prop :=
  p < 16384 ∧ ∀ x : Row, admissible x → test p (plus x) = test p (minus x)

def sample : List Row :=
  [(1,1,1,26),(1,1,2,25),(1,1,3,24),(1,1,4,23),(1,1,5,22),
   (1,1,6,21),(1,1,7,20),(1,1,8,19),(1,1,9,18),(1,1,13,14),(1,2,2,24)]

def cuts : List (Nat × Nat) :=
  [(0,511),(0,127),(0,1567),(0,399),(0,2287),(0,631),
   (0,311),(0,1179),(0,4699),(0,341),(14336,31)]

def legal (x : Row) : Bool :=
  let (a,b,c,d) := x
  0 < a && a ≤ b && b ≤ c && c ≤ d && d < 29 && (a+b+c+d)%29 == 0

theorem legal_iff {x : Row} : legal x ↔ admissible x := by
  simp [legal,admissible,and_assoc]

theorem sampled :
    sample.all legal = true ∧
      sample.map (fun x => (plus x,minus x)) = cuts := by
  decide +kernel

def permits (p : Nat) : Bool := cuts.all (fun m => test p m.1 == test p m.2)

def probes : List Nat := [0,2655,5590,8073,9146,10725,13932,15411]

def rowCheck (v : Nat) : Bool := !permits v || probes.contains v

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
theorem test_space : (List.range 16384).all rowCheck = true := by decide +kernel

theorem from_invariant {p : Nat} (h : invariant p) : p ∈ probes := by
  have h' : permits p := by
    apply List.all_eq_true.mpr
    intro m hm
    rw [← sampled.2] at hm
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
    exact beq_iff_eq.mpr (h.2 _ (legal_iff.mp (List.all_eq_true.mp sampled.1 _ hw)))
  have r := List.all_eq_true.mp test_space p (List.mem_range.mpr h.1)
  simpa [rowCheck,h'] using r

def star : List (Row × Row) :=
  [((16,21,24,26),(18,20,22,27)),((4,8,18,28),(10,12,16,20)),
   ((10,24,25,28),(12,22,26,27)),((9,10,15,24),(4,6,21,27)),
   ((7,11,15,25),(6,10,16,26)),((2,5,23,28),(12,13,15,18)),
   ((3,7,20,28),(8,12,15,23))]

def collision (a b : Nat) (xy : Row × Row) : Bool :=
  let (x,y) := xy
  let rx := plus x
  let ry := plus y
  legal x && legal y && support x == support y && extra x == 0 && extra y != 0 &&
  test a rx == 0 && test a ry == 0 && test b rx == 0 && test b ry == 0 &&
  (List.range 14).any (fun i => total x (i+1) != total y (i+1)) &&
  (List.range 14).any (fun i => total x (i+1)+total y (i+1) != 116)

set_option maxHeartbeats 2000000 in
theorem collision_all :
    probes.all (fun a => probes.all (fun b => star.any (collision a b))) = true := by
  decide +kernel

theorem two_miss {a b : Nat} (ha : invariant a) (hb : invariant b) :
    ∃ x y : Row, admissible x ∧ admissible y ∧ support x=support y ∧
      test a (plus x)=0 ∧ test a (plus y)=0 ∧ test b (plus x)=0 ∧ test b (plus y)=0 ∧
      ¬ oriented x y := by
  have e := List.all_eq_true.mp collision_all _ (from_invariant ha)
  have w := List.all_eq_true.mp e _ (from_invariant hb)
  obtain ⟨⟨x,y⟩,_,h⟩ := List.any_eq_true.mp w
  simp only [collision,Bool.and_eq_true,beq_iff_eq,legal_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,hs⟩,_⟩,_⟩,hax⟩,hay⟩,hbx⟩,hby⟩,hi⟩,hj⟩ := h
  refine ⟨x,y,hx,hy,hs,hax,hay,hbx,hby,?_⟩
  rintro (ht|ht)
  · obtain ⟨i,mi,ne⟩ := List.any_eq_true.mp hi
    have eq := ht ⟨i,List.mem_range.mp mi⟩
    exact (bne_iff_ne.mp ne) eq
  · obtain ⟨j,mj,ne⟩ := List.any_eq_true.mp hj
    have eq := ht ⟨j,List.mem_range.mp mj⟩
    exact (bne_iff_ne.mp ne) eq

end CubicBits
