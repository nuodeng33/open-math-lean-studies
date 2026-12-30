import Std

/-!
Arithmetic in the K3 path, exterior-power and hyperbolic enlargement arguments.
The geometric and K-theoretic arguments are supplied separately.
-/
namespace Crossing

def denProduct (L : List Rat) : Nat := (L.map Rat.den).prod

theorem den_sum (L : List Rat) : L.sum.den ∣ denProduct L := by
  induction L with
  | nil => simp [denProduct]
  | cons x l ih =>
    rw [List.sum_cons, Rat.den_add]
    change _ ∣ x.den * denProduct l
    exact Nat.dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
      (Nat.mul_dvd_mul (Nat.dvd_refl _) ih)

structure Vertex where
  outgoing : Rat
  remaining : List Rat
  balanced : outgoing + remaining.sum = 0

theorem cancel_vertex (v : Vertex) : v.outgoing.den ∣ denProduct v.remaining := by
  have h : v.outgoing = -v.remaining.sum := by
    calc
      v.outgoing = (v.outgoing + v.remaining.sum) - v.remaining.sum :=
        Rat.add_sub_cancel.symm
      _ = _ := by rw [v.balanced, Rat.sub_eq_add_neg, Rat.zero_add]
  rw [h, Rat.neg_den]
  exact den_sum _

def out (L : List Vertex) : Nat := (L.map (fun v => v.outgoing.den)).prod
def rest (L : List Vertex) : Nat := (L.map (fun v => denProduct v.remaining)).prod

theorem out_pos (L : List Vertex) : 0 < out L := by
  induction L with
  | nil => exact Nat.zero_lt_one
  | cons a b ih => exact Nat.mul_pos a.outgoing.den_pos ih

theorem cancel_all (L : List Vertex) : out L ∣ rest L := by
  induction L with
  | nil => exact Nat.dvd_refl 1
  | cons a b ih => exact Nat.mul_dvd_mul (cancel_vertex a) ih

theorem scaledDen (k : Nat) (b : Rat) :
    ((k : Rat) * b).den = b.den / k.gcd b.den := by
  rw [Rat.den_mul, Rat.den_natCast, Rat.num_natCast, Nat.one_mul, Int.natAbs_mul,
      Int.natAbs_natCast, Nat.gcd_mul_left_left_of_gcd_eq_one b.reduced]

theorem at_outgoing (k : Nat) (b : Rat) :
    b.den ∣ k * ((k : Rat) * b).den := by
  rw [scaledDen]
  have h := Nat.mul_dvd_mul (Nat.gcd_dvd_left k b.den) (Nat.dvd_refl (b.den / k.gcd b.den))
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right k b.den)] at h
  exact h

theorem at_incoming (k : Nat) (b : Rat) :
    k * ((k : Rat) * b).den ∣ k * b.den := by
  rw [scaledDen]
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))

def IsInt (q : Rat) : Prop := ∃ z : Int, q = ↑z

theorem closed_reading (M : Rat) (L : List Vertex)
    (h : ∃ z : Int, M * (out L : Rat) = (z : Rat) * (rest L : Rat)) :
    IsInt M := by
  obtain ⟨u,hu⟩ := cancel_all L
  obtain ⟨z,hz⟩ := h
  have h0 : (out L : Rat) ≠ 0 := by
    rw [Ne, Rat.natCast_eq_zero_iff]
    exact Nat.ne_of_gt (out_pos _)
  refine ⟨z * u, ?_⟩
  rw [hu, Nat.mul_comm (out L), Rat.natCast_mul, ← Rat.mul_assoc] at hz
  rw [Rat.intCast_mul, Rat.intCast_natCast]
  exact calc
    M = M * (out L : Rat) / (out L : Rat) := (Rat.mul_div_cancel h0).symm
    _ = _ := by rw [hz, Rat.mul_div_cancel h0]

/-- All assigned copies on one visible incoming leg. -/
structure Leg where
  b : Rat
  assigned : List Nat
  other : Nat

def scale (e : Leg) : Nat := e.assigned.prod * e.other
def gain (e : Leg) : Nat := scale e * (e.b.den / ((scale e : Rat) * e.b).den)

theorem leg_gain (e : Leg) : e.assigned.prod ∣ gain e := by
  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem leg_exact (e : Leg) :
    gain e * ((scale e : Rat) * e.b).den = scale e * e.b.den := by
  have h : ((scale e : Rat) * e.b).den ∣ e.b.den := by
    rw [scaledDen]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  rw [gain, Nat.mul_assoc, Nat.div_mul_cancel h]

def order (P : List Leg) : Nat := (P.map Leg.assigned).flatten.prod
def capacity (P : List Leg) : Nat := (P.map gain).prod

theorem nested (P : List Leg) : order P ∣ capacity P := by
  induction P with
  | nil => exact Nat.dvd_refl 1
  | cons a l ih =>
    rw [order, List.map_cons, List.flatten_cons, List.prod_append]
    exact Nat.mul_dvd_mul (leg_gain a) ih

theorem adams_reading (M : Rat) (L : List Vertex) (P : List Leg)
    (hok : order P ≠ 0)
    (h : ∃ z : Int, M * (out L : Rat) =
      ((z : Rat) * (capacity P : Rat)) * (rest L : Rat)) :
    IsInt (M / (order P : Rat)) := by
  obtain ⟨w,hw⟩ := nested P
  obtain ⟨z,hz⟩ := h
  apply closed_reading _ L
  refine ⟨z * w, ?_⟩
  have h0 : (order P : Rat) ≠ 0 := by
    rw [Ne, Rat.natCast_eq_zero_iff]
    exact hok
  rw [Rat.intCast_mul, Rat.intCast_natCast]
  rw [hw, Nat.mul_comm (order P), Rat.natCast_mul, ← Rat.mul_assoc,
      Rat.mul_assoc ((z : Rat) * (w : Rat)), Rat.mul_comm (order P : Rat),
      ← Rat.mul_assoc] at hz
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm (order P : Rat)⁻¹,
      ← Rat.mul_assoc, hz, Rat.mul_assoc, Rat.mul_inv_cancel _ h0, Rat.mul_one]

def diff (f : Nat → Rat) (n : Nat) := f (n+1) - f n

def vanishes : Nat → (Nat → Rat) → Prop
  | 0, f => ∀ n, f n = 0
  | d+1, f => vanishes d (diff f)

theorem sub_int {x y : Rat} (hx : IsInt x) (hy : IsInt y) : IsInt (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b, (Rat.intCast_sub _ _).symm⟩

theorem backwards (f : Nat → Rat) (hd : ∀ n, IsInt (diff f n))
    (N : Nat) (ht : ∀ n, N ≤ n → IsInt (f n)) : ∀ n, IsInt (f n) := by
  induction N with
  | zero => exact fun n => ht n (Nat.zero_le _)
  | succ N ih =>
    apply ih
    intro n hn
    have t := sub_int (ht (n+1) (by omega)) (hd n)
    rw [diff, Rat.sub_eq_add_neg (f (n+1)) (f (n+1) - f n), Rat.neg_sub, Rat.add_comm, Rat.sub_add_cancel] at t
    exact t

theorem recover (d : Nat) (f : Nat → Rat) (hd : vanishes d f)
    (N : Nat) (ht : ∀ n, N ≤ n → IsInt (f n)) : ∀ n, IsInt (f n) := by
  induction d generalizing f with
  | zero =>
    intro n
    exact ⟨0, (hd n).trans Rat.intCast_zero.symm⟩
  | succ d ih =>
    apply backwards f _ N ht
    apply ih (diff f) hd
    exact fun n hn => sub_int (ht (n+1) (by omega)) (ht n hn)

theorem vanishes_smul (d : Nat) (c : Rat) (f : Nat → Rat) (hf : vanishes d f) :
    vanishes d (fun n => c * f n) := by
  induction d generalizing f with
  | zero =>
    intro n
    simp only [hf n, Rat.mul_zero]
  | succ d ih =>
    have he : diff (fun n => c * f n) = (fun n => c * diff f n) := by
      funext n
      simp only [diff, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
    rw [vanishes, he]
    exact ih (diff f) hf

theorem vanishes_add (d : Nat) (f g : Nat → Rat) (hf : vanishes d f) (hg : vanishes d g) :
    vanishes d (fun n => f n + g n) := by
  induction d generalizing f g with
  | zero =>
    intro n
    simp only [hf n, hg n, Rat.add_zero]
  | succ d ih =>
    have he : diff (fun n => f n + g n) = (fun n => diff f n + diff g n) := by
      funext n
      simp only [diff, Rat.sub_eq_add_neg, Rat.neg_add]
      ac_rfl
    rw [vanishes, he]
    exact ih (diff f) (diff g) hf hg

theorem vanishes_linear (d : Nat) (f g : Nat → Rat)
    (hf : vanishes d f) (c : Rat) (hg : ∀ n, g (n+1) = g n + c) :
    vanishes (d+1) (fun n => g n * f n) := by
  induction d generalizing f g with
  | zero =>
    rw [vanishes]
    intro n
    simp only [diff,hf _,Rat.mul_zero,Rat.sub_self]
  | succ d ih =>
    have he : diff (fun n => g n * f n) =
        (fun n => g (n+1) * diff f n + c * f n) := by
      funext n
      simp only [diff, hg n, Rat.sub_eq_add_neg, Rat.add_mul, Rat.mul_add, Rat.mul_neg]
      rw [Rat.neg_add, Rat.add_assoc _ (_+_) (c * f n),
          Rat.add_assoc _ (-(c * f n)) (c * f n), Rat.neg_add_cancel, Rat.add_zero]
    rw [vanishes, he]
    exact vanishes_add _ _ _ (ih (diff f) (fun n => g (n+1)) hf (fun n => hg (n+1)))
      (vanishes_smul _ _ _ hf)

theorem vanishes_const (d : Nat) (c : Rat) :
    vanishes (d+1) (fun _ => c) := by
  induction d generalizing c with
  | zero =>
    intro n
    exact Rat.sub_self
  | succ d ih =>
    rw [vanishes]
    have eq : diff (fun _ => c) = (fun _ => 0) := by
      funext
      exact Rat.sub_self
    rw [eq]
    exact ih 0

def loopPoly : List Rat → Nat → Rat
  | [], _ => 0
  | a::p, n => a + (21 + 2*(n : Rat)) * loopPoly p n

theorem polynomial (p : List Rat) : vanishes p.length (loopPoly p) := by
  induction p with
  | nil => exact fun _ => rfl
  | cons a p ih =>
    have hg : ∀ n : Nat, (21 + 2*((n+1 : Nat) : Rat)) = (21 + 2*(n : Rat)) + 2 := by
      intro n
      rw [Rat.natCast_add, Rat.mul_add, ← Rat.add_assoc]
      change _ + 2 * 1 = _
      rw [Rat.mul_one]
    exact vanishes_add _ _ _ (vanishes_const _ a)
      (vanishes_linear _ _ (fun n => 21 + 2*(n : Rat)) ih 2 hg)

theorem all_sizes (p : List Rat) (N : Nat)
    (ht : ∀ n, N ≤ n → IsInt (loopPoly p n)) : IsInt (loopPoly p 0) :=
  recover p.length _ (polynomial p) N ht 0

#print axioms den_sum
#print axioms cancel_vertex
#print axioms out_pos
#print axioms cancel_all
#print axioms scaledDen
#print axioms at_outgoing
#print axioms at_incoming
#print axioms closed_reading
#print axioms leg_gain
#print axioms leg_exact
#print axioms nested
#print axioms adams_reading
#print axioms sub_int
#print axioms backwards
#print axioms recover
#print axioms vanishes_smul
#print axioms vanishes_add
#print axioms vanishes_linear
#print axioms vanishes_const
#print axioms polynomial
#print axioms all_sizes

end Crossing
