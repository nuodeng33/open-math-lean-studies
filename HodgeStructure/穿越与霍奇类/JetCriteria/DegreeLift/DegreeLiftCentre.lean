import DegreeLiftWitness

/-!
The centred additive invariant modulo two. Clearing denominators by all
sufficiently divisible levels permits signed relations from unrelated levels.
-/
namespace DegreeLift

def centre (N : Nat) : Probe where
  atLevel d a := 2 * ((N*a/d : Nat) : Int) - N
  scale d a k hk := by rw [Nat.mul_left_comm, Nat.mul_div_mul_left _ _ hk]

def wt (d a : Nat) : Int := 2*(a : Int)-d

@[simp] theorem centre_lift (a m : Nat) {d : Nat} (hd : 0 < d) :
    (letter d a).eval (centre (d*m)) = (m : Int) * wt d a := by
  simp only [letter,centre,wt,Nat.mul_assoc,Nat.mul_div_cancel_left _ hd,
    Int.natCast_mul]
  grind only

theorem centre_reduce (a m : Nat) {d : Nat} (hd : 0 < d) :
    ∃ c : Int, (letter d (a % d)).eval (centre (d*m))
                 = (m : Int) * (wt d a + 2*d*c) := by
  refine ⟨-((a / d : Nat) : Int),?_⟩
  rw [centre_lift _ _ hd]
  have h := congrArg Int.ofNat (Nat.mod_add_div a d)
  change ((a%d+d*(a/d): Nat) : Int) = (a:Int) at h
  rw [Int.natCast_add, Int.natCast_mul] at h
  unfold wt
  have he : ((a % d : Nat) : Int) = (a : Int) - (d : Int) * ((a / d : Nat) : Int) := by omega
  rw [he]
  grind only

theorem root_weights {d : Nat} (hd : 0 < d) (k i t p m : Nat) :
    ∃ c : Int, (firstLetters d k i t p).eval (centre (d*m)) =
      (m : Int) * (p * wt d (t*i) + t*(p : Int)*k*((p : Int)-1) + 2*d*c) := by
  induction p with
  | zero =>
    refine ⟨0,?_⟩
    simp [firstLetters,tuple]
  | succ p ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨z,hz⟩ := centre_reduce (t*(i+p*k)) m hd
    refine ⟨c+z,?_⟩
    rw [step_first,hc,hz]
    simp only [wt,Int.natCast_add,Int.natCast_mul,Int.natCast_succ]
    grind only

def Periodic (x : Word) : Prop :=
  ∃ d : Nat, 0 < d ∧ ∀ m : Nat, ∃ c : Int, x.eval (centre (d*m)) = 2*(d : Int)*m*c

theorem periodic_add {x y} (hx : Periodic x) (hy : Periodic y) : Periodic (x+y) := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨k,hk,hy⟩ := hy
  refine ⟨d*k,Nat.mul_pos hd hk,?_⟩
  intro m
  obtain ⟨c,hc⟩ := hx (k*m)
  obtain ⟨z,hz⟩ := hy (d*m)
  refine ⟨c+z,?_⟩
  rw [eval_add,Nat.mul_assoc,hc,Nat.mul_left_comm d k m,hz]
  simp only [Int.natCast_mul]
  grind only

theorem periodic_span {P : Word → Prop} (hP : ∀ x, P x → Periodic x)
    {x : Word} (hx : Span P x) : Periodic x := by
  induction hx with
  | gen h => exact hP _ h
  | zero =>
    exact ⟨1,by decide,fun _ => ⟨0,by simp⟩⟩
  | add _ _ hi hj => exact periodic_add hi hj
  | neg _ hi =>
    obtain ⟨d,hd,h⟩ := hi
    refine ⟨d,hd,?_⟩
    intro m
    obtain ⟨k,hk⟩ := h m
    exact ⟨-k,by rw [eval_neg,hk]; grind only⟩

theorem periodic_linear {x} (h : Span LinearGen x) : Periodic x := by
  refine periodic_span ?_ h
  intro y hy
  cases hy with
  | @pair d a ha had =>
    have hd : 0 < d := by omega
    refine ⟨d,hd,fun m => ⟨0,?_⟩⟩
    rw [eval_add,centre_lift _ _ hd,centre_lift _ _ hd]
    simp only [wt, Int.ofNat_sub (Nat.le_of_lt had)]
    grind only
  | @half k hk =>
    have hd : 0 < 2*k := by omega
    refine ⟨_,hd,fun m => ⟨0,?_⟩⟩
    rw [centre_lift _ _ hd]
    simp [wt]

theorem odd_or_two {p : Nat} (hp : Prime p) : p = 2 ∨ ∃ v : Nat, p = 2*v + 1 := by
  by_cases h : 2 ∣ p
  · have := hp.2 _ h
    omega
  · exact Or.inr ⟨p / 2,by omega⟩

theorem last_weight {d : Nat} (hd : 0 < d) (a t m : Nat) :
    ∃ c : Int,
      (letter d (t*(d-a%d)%d)).eval (centre (d*m)) =
       (m : Int) * (-(2*(t : Int)*a) - d + 2*d*c) := by
  obtain ⟨z,hz⟩ := centre_reduce (t*(d-a%d)) m hd
  refine ⟨z + t*(1 + ((a/d : Nat):Int)),?_⟩
  rw [hz]
  have h : ((a%d+d*(a/d): Nat) : Int) = (a:Int) :=
    congrArg Int.ofNat (Nat.mod_add_div a d)
  rw [Int.natCast_add, Int.natCast_mul] at h
  have he : ((a % d : Nat) : Int) = (a : Int) - (d : Int) * ((a / d : Nat) : Int) := by omega
  simp only [wt,Int.natCast_mul,Int.ofNat_sub (Nat.le_of_lt (Nat.mod_lt a hd)),he]
  grind only

theorem periodic_standard {p k : Nat} (hp : Prime p) (hk : 0 < k) (i t : Nat) :
    Periodic (standardWord p k i t) := by
  have hpp := hp.1
  have hd : 0 < p*k := Nat.mul_pos (by omega) hk
  refine ⟨p*k,hd,?_⟩
  intro m
  obtain ⟨c,hc⟩ := root_weights hd k i t p m
  obtain ⟨z,hz⟩ := last_weight hd (p*i) t m
  rw [standardWord,eval_add,eval_add,hc,hz]
  rcases odd_or_two hp with h | ⟨v,h⟩
  · subst p
    obtain ⟨w,hw⟩ := centre_reduce (t*k) m hd
    refine ⟨c + z + w + t - 2,?_⟩
    rw [ite_eq_left rfl, hw]
    simp only [wt, Int.natCast_mul]
    grind only

  · refine ⟨c + z + v*(t:Int) - v - 1,?_⟩
    rw [ite_eq_right (by omega : p ≠ 2),eval_zero,h]
    simp only [wt,Int.natCast_mul,Int.natCast_add]
    grind only

theorem periodic_usual {x} (h : UsualAny x) : Periodic x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  refine periodic_add (periodic_linear ha) (periodic_span ?_ hb)
  intro _ h
  obtain ⟨_,p,k,i,t,rfl,hp,hk,_,_,_,_,rfl⟩ := h
  exact periodic_standard hp (by omega) _ _

end DegreeLift
