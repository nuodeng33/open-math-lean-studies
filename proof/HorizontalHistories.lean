module
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace MF25.ChapterSix.HistoryJets
open Polynomial
noncomputable section
abbrev Pol := Polynomial ℝ
structure Jet (τ : ℝ) (d : ℕ) (p : Pol) : Prop where
  cap : p.natDegree ≤ d
  next : 4 * p.coeff (d-1) = (d:ℝ) * τ * p.coeff d

theorem cap_add {p q : Pol} {d : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p+q).natDegree ≤ d := (natDegree_add_le _ _).trans (max_le hp hq)
theorem cap_mul {p q : Pol} {d e : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ e) :
    (p*q).natDegree ≤ d+e := (natDegree_mul_le).trans (Nat.add_le_add hp hq)
theorem cap_scale (r : ℝ) {p : Pol} {d : ℕ} (h : p.natDegree ≤ d) :
    (C r*p).natDegree ≤ d := (natDegree_C_mul_le _ _).trans h

theorem Jet.lower {p : Pol} {τ : ℝ} {d : ℕ} (h : p.natDegree + 2 ≤ d) :
    Jet τ d p := by
  refine ⟨by omega, ?_⟩
  rw [coeff_eq_zero_of_natDegree_lt (p:=p) (n:=d-1) (by omega),
    coeff_eq_zero_of_natDegree_lt (p:=p) (n:=d) (by omega)]
  ring
theorem Jet.add {p q : Pol} {τ : ℝ} {d : ℕ} (h : Jet τ d p) (k : Jet τ d q) :
    Jet τ d (p+q) := by
  refine ⟨cap_add h.cap k.cap, ?_⟩
  simp only [coeff_add, mul_add]
  rw [h.next,k.next]
theorem Jet.scale {p : Pol} {τ : ℝ} {d : ℕ} (h : Jet τ d p) (r : ℝ) :
    Jet τ d (C r*p) := by
  refine ⟨cap_scale r h.cap, ?_⟩
  simp only [coeff_C_mul]
  linear_combination r * h.next
theorem Jet.mul {p q : Pol} {τ : ℝ} {d e : ℕ} (h : Jet τ d p) (k : Jet τ e q)
    (hd : 0<d) (he : 0<e) : Jet τ (d+e) (p*q) := by
  refine ⟨cap_mul h.cap k.cap, ?_⟩
  have hh := congrArg (fun r : Pol => r.coeff 1) (reflect_mul p q h.cap k.cap)
  simp only [coeff_reflect, mul_coeff_one, revAt_le (show 1 ≤ d+e by omega),
    revAt_le (show 1 ≤ d by omega), revAt_le (show 1 ≤ e by omega),
    revAt_le (Nat.zero_le _), Nat.sub_zero] at hh
  rw [hh, coeff_mul_add_eq_of_natDegree_le h.cap k.cap, Nat.cast_add]
  linear_combination (q.coeff e) * h.next + (p.coeff d) * k.next

theorem quarticJet (p : Pol) (hd : p.natDegree = 4) (hm : p.Monic) :
    Jet (p.coeff 3) 4 p := by
  refine ⟨hd.le, ?_⟩
  have hc : p.coeff 4 = 1 := hd ▸ hm.coeff_natDegree
  simp [hc]



abbrev Params := Nat → Nat → Nat → ℝ
def quad (v : Params) : Pol := (X + C (v 1 0 0)) * (X + C (v 1 1 0))
theorem quad_cap (v : Params) : (quad v).natDegree ≤ 2 := by
  exact cap_mul (d:=1) (e:=1) (natDegree_X_add_C _).le (natDegree_X_add_C _).le
theorem quad_head (v : Params) : (quad v).coeff 2 = 1 := by
  change (((X:Pol)+C (v 1 0 0))*(X+C (v 1 1 0))).coeff (1+1) = 1
  rw [coeff_mul_add_eq_of_natDegree_le (natDegree_X_add_C _).le (natDegree_X_add_C _).le]
  simp

def affine (v : Params) (side : Nat) : Pol := C (v 2 side 0) + C (v 2 side 1) * X
theorem affine_cap (v : Params) (side : Nat) : (affine v side).natDegree ≤ 1 := by
  exact cap_add ((natDegree_C _).le.trans (by decide)) (cap_scale _ natDegree_X_le)
def quart (v : Params) : Pol := (quad v + affine v 0) * (quad v + affine v 1)
theorem quart_jet (v : Params) : Jet ((quart v).coeff 3) 4 (quart v) := by
  have cap (i : Nat) : (quad v + affine v i).natDegree ≤ 2 :=
    cap_add (quad_cap v) ((affine_cap v i).trans (by decide))
  have top (i : Nat) : (quad v + affine v i).coeff 2 = 1 := by
    rw [coeff_add, quad_head, coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (affine_cap _ _) (by decide : 1<2)), add_zero]
  have head : (quart v).coeff 4 = 1 := by
    change ((quad v + affine v 0) * (quad v + affine v 1)).coeff (2+2) = 1
    rw [coeff_mul_add_eq_of_natDegree_le (cap _) (cap _), top, top, one_mul]
  exact ⟨cap_mul (cap 0) (cap 1), by simp [head]⟩


theorem Jet.ofCap {p : Pol} {τ : ℝ} {d z : ℕ} (h : p.natDegree ≤ d) (hn : d+2 ≤ z) :
    Jet τ z p := Jet.lower (by omega)
theorem Jet.sub {p q : Pol} {t : ℝ} {d : Nat} (h : Jet t d p) (k : Jet t d q) :
    Jet t d (p-q) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le h.cap k.cap), ?_⟩
  simp only [coeff_sub, mul_sub]
  rw [h.next, k.next]
theorem dropped {a b u v u' v' : Pol} :
  (a+u)*(b+v) - (a+u')*(b+v') = ((a*(v-v'))+((u-u')*b)) + ((u*v)-(u'*v')) := by ring
theorem dropSquare {a u v u' v' : Pol} :
  (a+u)*(a+v) - (a+u')*(a+v') = a*((u+v)-(u'+v')) + ((u*v)-(u'*v')) := by ring
theorem headExpand (a b u v : Pol) :
    (a+u)*(b+v)-a*b = (a*v+u*b) + u*v := by ring
theorem cancelTop (B H P : Pol) : B*H - P*P = (B-P*H)*H - (P-H*H)*P := by ring
theorem readSlope {t : ℝ} {p : Pol} (h : Jet t 56 p) : p.coeff 55 = 14*t*p.coeff 56 := by
  have k := h.next
  change 4 * p.coeff 55 = (56 : ℝ) * t * p.coeff 56 at k
  linarith only [k]
namespace Path17
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C ((v 5 0 8 + v 5 1 8) - (v 6 0 8)) * (p8 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 8 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p16 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - (p24 v)
def sd6 (v : Params) : Pol := ((((C (((v 6 0 0) + (v 6 1 0)) - ((v 5 0 0) + (v 5 1 0))) * (1:Pol)) + (C (((v 6 0 1) + (v 6 1 1)) - ((v 5 0 1) + (v 5 1 1))) * (X:Pol))) + (C (((v 6 0 2) + (v 6 1 2)) - ((v 5 0 2) + (v 5 1 2))) * (quad v))) + (C (((v 6 0 4) + (v 6 1 4)) - ((v 5 0 4) + (v 5 1 4))) * (quart v)))
theorem jsd6 (v : Params) : Jet ((quart v).coeff 3) 4 (sd6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
theorem reduce6 (v : Params) : ((l6 v) + (r6 v)) - ((l5 v) + (r5 v)) = (sd6 v) := by
  simp only [l6, r6, l5, r5, sd6, map_add, map_sub]
  ring
theorem j16 (v : Params) : Jet ((quart v).coeff 3) 16 (p16 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
  rw [dropSquare, reduce6]
  exact (Jet.add (Jet.mul (d:=12) (e:=4) (j12 v) (jsd6 v) (by decide) (by decide)) (Jet.sub (Jet.mul (d:=8) (e:=8) (jl6 v) (jr6 v) (by decide) (by decide)) (Jet.mul (d:=8) (e:=8) (jl5 v) (jr5 v) (by decide) (by decide))))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 12 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 12) * (p12 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 12 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p32 (v : Params) : Pol := (((p16 v) + (l7 v)) * ((p16 v) + (r7 v)))
theorem j32 (v : Params) : Jet ((quart v).coeff 3) 32 (p32 v) := (Jet.mul (d:=16) (e:=16) (Jet.add (j16 v) (Jet.ofCap (jl7 v).cap (by decide : 12+2 ≤ 16))) (Jet.add (j16 v) (Jet.ofCap (jr7 v).cap (by decide : 12+2 ≤ 16))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := (((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 16) * (p16 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 16 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 16)) ((j16 v).scale _))
def p56 (v : Params) : Pol := (((p32 v) + (l8 v)) * ((p24 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=32) (e:=24) (Jet.add (j32 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 32))) (Jet.add (j24 v) (Jet.ofCap (jr8 v).cap (by decide : 16+2 ≤ 24))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 32)) (cap_scale _ (j32 v).cap)) (by decide : 32+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path17

namespace Path18
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v)))
theorem cr5 (v : Params) : (r5 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p16 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((quart v) + (r5 v)))
theorem j16 (v : Params) : Jet ((quart v).coeff 3) 16 (p16 v) := (Jet.mul (d:=12) (e:=4) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (quart_jet v) (Jet.ofCap (cr5 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l6 (v : Params) : Pol := ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v))) + (C (v 6 0 12) * (p12 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 12 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r6 (v : Params) : Pol := ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v))) + (C (v 6 1 12) * (p12 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 12 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p32 (v : Params) : Pol := (((p16 v) + (l6 v)) * ((p16 v) + (r6 v)))
theorem j32 (v : Params) : Jet ((quart v).coeff 3) 32 (p32 v) := (Jet.mul (d:=16) (e:=16) (Jet.add (j16 v) (Jet.ofCap (jl6 v).cap (by decide : 12+2 ≤ 16))) (Jet.add (j16 v) (Jet.ofCap (jr6 v).cap (by decide : 12+2 ≤ 16))) (by decide) (by decide))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 12 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * (p12 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 12 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p24 (v : Params) : Pol := ((p16 v) + (l7 v)) * ((p16 v) + (r7 v)) - (p32 v)
def sd7 (v : Params) : Pol := (((((C (((v 7 0 0) + (v 7 1 0)) - ((v 6 0 0) + (v 6 1 0))) * (1:Pol)) + (C (((v 7 0 1) + (v 7 1 1)) - ((v 6 0 1) + (v 6 1 1))) * (X:Pol))) + (C (((v 7 0 2) + (v 7 1 2)) - ((v 6 0 2) + (v 6 1 2))) * (quad v))) + (C (((v 7 0 4) + (v 7 1 4)) - ((v 6 0 4) + (v 6 1 4))) * (quart v))) + (C (((v 7 0 8) + (v 7 1 8)) - ((v 6 0 8) + (v 6 1 8))) * (p8 v)))
theorem jsd7 (v : Params) : Jet ((quart v).coeff 3) 8 (sd7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
theorem reduce7 (v : Params) : ((l7 v) + (r7 v)) - ((l6 v) + (r6 v)) = (sd7 v) := by
  simp only [l7, r7, l6, r6, sd7, map_add, map_sub]
  ring
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := by
  change Jet _ _ (((p16 v) + (l7 v)) * ((p16 v) + (r7 v)) - ((p16 v) + (l6 v)) * ((p16 v) + (r6 v)))
  rw [dropSquare, reduce7]
  exact (Jet.add (Jet.mul (d:=16) (e:=8) (j16 v) (jsd7 v) (by decide) (by decide)) (Jet.sub (Jet.mul (d:=12) (e:=12) (jl7 v) (jr7 v) (by decide) (by decide)) (Jet.mul (d:=12) (e:=12) (jl6 v) (jr6 v) (by decide) (by decide))))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := (((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 16) * (p16 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 16 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 16)) ((j16 v).scale _))
def p56 (v : Params) : Pol := (((p32 v) + (l8 v)) * ((p24 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=32) (e:=24) (Jet.add (j32 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 32))) (Jet.add (j24 v) (Jet.ofCap (jr8 v).cap (by decide : 16+2 ≤ 24))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 32)) (cap_scale _ (j32 v).cap)) (by decide : 32+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path18

namespace Path22
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := ((((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v))) + (C (v 4 1 4) * (quart v)))
theorem jr4 (v : Params) : Jet ((quart v).coeff 3) 4 (r4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p16 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((p8 v) + (r4 v)))
theorem j16 (v : Params) : Jet ((quart v).coeff 3) 16 (p16 v) := (Jet.mul (d:=8) (e:=8) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (j8 v) (Jet.ofCap (jr4 v).cap (by decide : 4+2 ≤ 8))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := ((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 4 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p24 (v : Params) : Pol := (((p16 v) + (l5 v)) * ((p8 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=16) (e:=8) (Jet.add (j16 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 16))) (Jet.add (j8 v) (Jet.ofCap (jr5 v).cap (by decide : 4+2 ≤ 8))) (by decide) (by decide))
def l6 (v : Params) : Pol := ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v))) + (C (v 6 0 16) * (p16 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 16 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def r6 (v : Params) : Pol := ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v))) + (C (v 6 1 16) * (p16 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 16 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def p48 (v : Params) : Pol := (((p24 v) + (l6 v)) * ((p24 v) + (r6 v)))
theorem j48 (v : Params) : Jet ((quart v).coeff 3) 48 (p48 v) := (Jet.mul (d:=24) (e:=24) (Jet.add (j24 v) (Jet.ofCap (jl6 v).cap (by decide : 16+2 ≤ 24))) (Jet.add (j24 v) (Jet.ofCap (jr6 v).cap (by decide : 16+2 ≤ 24))) (by decide) (by decide))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 16) * (p16 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 16 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (((v 6 0 8 + v 6 1 8) - (v 7 0 8)) + (v 6 0 16 * v 6 1 16 - v 7 0 16 * ((v 6 0 16 + v 6 1 16) - (v 7 0 16)))) * (p8 v))) + (C ((v 6 0 16 + v 6 1 16) - (v 7 0 16)) * (p16 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 16 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def p28 (v : Params) : Pol := ((p24 v) + (l7 v)) * ((p24 v) + (r7 v)) - (p48 v)
def short7 (v : Params) : Pol := ((((C (((v 7 0 0) + (v 7 1 0)) - ((v 6 0 0) + (v 6 1 0))) * (1:Pol)) + (C (((v 7 0 1) + (v 7 1 1)) - ((v 6 0 1) + (v 6 1 1))) * (X:Pol))) + (C (((v 7 0 2) + (v 7 1 2)) - ((v 6 0 2) + (v 6 1 2))) * (quad v))) + (C (((v 7 0 4) + (v 7 1 4)) - ((v 6 0 4) + (v 6 1 4))) * (quart v)))
theorem jshort7 (v : Params) : Jet ((quart v).coeff 3) 4 (short7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def uf (v : Params) : Pol := (((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v)))
theorem juf (v : Params) : Jet ((quart v).coeff 3) 8 (uf v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def vf (v : Params) : Pol := (((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (((v 6 0 8 + v 6 1 8) - (v 7 0 8)) + (v 6 0 16 * v 6 1 16 - v 7 0 16 * ((v 6 0 16 + v 6 1 16) - (v 7 0 16)))) * (p8 v)))
theorem jvf (v : Params) : Jet ((quart v).coeff 3) 8 (vf v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def uo (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem juo (v : Params) : Jet ((quart v).coeff 3) 8 (uo v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def vo (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v)))
theorem jvo (v : Params) : Jet ((quart v).coeff 3) 8 (vo v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
theorem p16dev (v : Params) : Jet ((quart v).coeff 3) 12 ((p16 v) - (p8 v)*(p8 v)) := by
  change Jet _ _ (((p8 v) + (l4 v)) * ((p8 v) + (r4 v)) - (p8 v)*(p8 v))
  rw [headExpand]
  exact (Jet.add (Jet.add (Jet.mul (d:=8) (e:=4) (j8 v) (jr4 v) (by decide) (by decide)) (Jet.mul (d:=4) (e:=8) (jl4 v) (j8 v) (by decide) (by decide))) (Jet.ofCap (cap_mul (d:=4) (e:=4) (jl4 v).cap (jr4 v).cap) (by decide : 8+2 ≤ 12)))
theorem p24dev (v : Params) : Jet ((quart v).coeff 3) 20 ((p24 v) - (p16 v)*(p8 v)) := by
  change Jet _ _ (((p16 v) + (l5 v)) * ((p8 v) + (r5 v)) - (p16 v)*(p8 v))
  rw [headExpand]
  exact (Jet.add (Jet.add (Jet.mul (d:=16) (e:=4) (j16 v) (jr5 v) (by decide) (by decide)) (Jet.ofCap (cap_mul (d:=8) (e:=8) (jl5 v).cap (j8 v).cap) (by decide : 16+2 ≤ 20))) (Jet.ofCap (cap_mul (d:=8) (e:=4) (jl5 v).cap (jr5 v).cap) (by decide : 12+2 ≤ 20)))
theorem cancel28 (v : Params) : Jet ((quart v).coeff 3) 28 ((p24 v)*(p8 v)-(p16 v)*(p16 v)) := by
  rw [cancelTop]
  exact (Jet.mul (d:=20) (e:=8) (p24dev v) (j8 v) (by decide) (by decide)).sub (Jet.mul (d:=12) (e:=16) (p16dev v) (j16 v) (by decide) (by decide))
theorem headSum (v : Params) : (l7 v + r7 v) - (l6 v + r6 v) = C ((v 6 0 16) * (v 6 1 16) - (v 7 0 16) * ((v 6 0 16 + v 6 1 16) - (v 7 0 16))) * p8 v + short7 v := by
  simp only [l7,r7,l6,r6,short7,map_add,map_sub,map_mul]
  ring
theorem j28 (v : Params) : Jet ((quart v).coeff 3) 28 (p28 v) := by
  change Jet _ _ (((p24 v) + (l7 v)) * ((p24 v) + (r7 v)) - ((p24 v) + (l6 v)) * ((p24 v) + (r6 v)))
  rw [dropSquare,headSum]
  have trans : ((p24 v * (Polynomial.C ((v 6 0 16) * (v 6 1 16) - (v 7 0 16) * ((v 6 0 16 + v 6 1 16) - (v 7 0 16))) * p8 v + short7 v)) + (l7 v*r7 v - l6 v*r6 v)) = (((C (((v 6 0 16) * (v 6 1 16) - (v 7 0 16) * ((v 6 0 16 + v 6 1 16) - (v 7 0 16)))) * (p24 v * p8 v - p16 v * p16 v)) + ((p24 v) * (short7 v))) + (((((C (v 7 0 16) * (p16 v)) * (vf v)) + ((uf v) * (C ((v 6 0 16 + v 6 1 16) - (v 7 0 16)) * (p16 v)))) + ((uf v) * (vf v))) - ((((C (v 6 0 16) * (p16 v)) * (vo v)) + ((uo v) * (C (v 6 1 16) * (p16 v)))) + ((uo v) * (vo v))))) := by
    change ((p24 v * (Polynomial.C ((v 6 0 16) * (v 6 1 16) - (v 7 0 16) * ((v 6 0 16 + v 6 1 16) - (v 7 0 16))) * p8 v + short7 v)) + ((uf v + Polynomial.C (v 7 0 16)*p16 v)*(vf v + Polynomial.C ((v 6 0 16 + v 6 1 16) - (v 7 0 16))*p16 v) - (uo v + Polynomial.C (v 6 0 16)*p16 v)*(vo v + Polynomial.C (v 6 1 16)*p16 v))) = _
    simp only [map_sub, map_mul]
    ring
  rw [trans]
  exact (Jet.add (Jet.add ((cancel28 v).scale _) (Jet.mul (d:=24) (e:=4) (j24 v) (jshort7 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_add (cap_add (cap_mul (d:=16) (e:=8) (cap_scale _ (j16 v).cap) (jvf v).cap) (cap_mul (d:=8) (e:=16) (juf v).cap (cap_scale _ (j16 v).cap))) (le_trans (cap_mul (d:=8) (e:=8) (juf v).cap (jvf v).cap) (by decide : 16 ≤ 24))) (cap_add (cap_add (cap_mul (d:=16) (e:=8) (cap_scale _ (j16 v).cap) (jvo v).cap) (cap_mul (d:=8) (e:=16) (juo v).cap (cap_scale _ (j16 v).cap))) (le_trans (cap_mul (d:=8) (e:=8) (juo v).cap (jvo v).cap) (by decide : 16 ≤ 24))))) (by decide : 24+2 ≤ 28)))
def l8 (v : Params) : Pol := (((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := (((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 16) * (p16 v))) + (C (v 8 1 24) * (p24 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 24 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 24)) ((j24 v).scale _))
def p56 (v : Params) : Pol := (((p28 v) + (l8 v)) * ((p28 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=28) (e:=28) (Jet.add (j28 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 28))) (Jet.add (j28 v) (Jet.ofCap (jr8 v).cap (by decide : 24+2 ≤ 28))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 28)) (cap_scale _ (j28 v).cap)) (by decide : 28 ≤ 48)) (cap_scale _ (j48 v).cap)) (by decide : 48+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path22

namespace Path23
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C ((v 5 0 8 + v 5 1 8) - (v 6 0 8)) * (p8 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 8 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p16 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - (p24 v)
def sd6 (v : Params) : Pol := ((((C (((v 6 0 0) + (v 6 1 0)) - ((v 5 0 0) + (v 5 1 0))) * (1:Pol)) + (C (((v 6 0 1) + (v 6 1 1)) - ((v 5 0 1) + (v 5 1 1))) * (X:Pol))) + (C (((v 6 0 2) + (v 6 1 2)) - ((v 5 0 2) + (v 5 1 2))) * (quad v))) + (C (((v 6 0 4) + (v 6 1 4)) - ((v 5 0 4) + (v 5 1 4))) * (quart v)))
theorem jsd6 (v : Params) : Jet ((quart v).coeff 3) 4 (sd6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
theorem reduce6 (v : Params) : ((l6 v) + (r6 v)) - ((l5 v) + (r5 v)) = (sd6 v) := by
  simp only [l6, r6, l5, r5, sd6, map_add, map_sub]
  ring
theorem j16 (v : Params) : Jet ((quart v).coeff 3) 16 (p16 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
  rw [dropSquare, reduce6]
  exact (Jet.add (Jet.mul (d:=12) (e:=4) (j12 v) (jsd6 v) (by decide) (by decide)) (Jet.sub (Jet.mul (d:=8) (e:=8) (jl6 v) (jr6 v) (by decide) (by decide)) (Jet.mul (d:=8) (e:=8) (jl5 v) (jr5 v) (by decide) (by decide))))
def l7 (v : Params) : Pol := (((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v))) + (C (v 7 0 16) * (p16 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 16 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 16)) ((j16 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 12) * (p12 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 12 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p40 (v : Params) : Pol := (((p24 v) + (l7 v)) * ((p16 v) + (r7 v)))
theorem j40 (v : Params) : Jet ((quart v).coeff 3) 40 (p40 v) := (Jet.mul (d:=24) (e:=16) (Jet.add (j24 v) (Jet.ofCap (jl7 v).cap (by decide : 16+2 ≤ 24))) (Jet.add (j16 v) (Jet.ofCap (jr7 v).cap (by decide : 12+2 ≤ 16))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := ((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 12 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p56 (v : Params) : Pol := (((p40 v) + (l8 v)) * ((p16 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=40) (e:=16) (Jet.add (j40 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 40))) (Jet.add (j16 v) (Jet.ofCap (jr8 v).cap (by decide : 12+2 ≤ 16))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 40)) (cap_scale _ (j40 v).cap)) (by decide : 40+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path23

namespace Path24
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C ((v 5 0 8 + v 5 1 8) - (v 6 0 8)) * (p8 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 8 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p16 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - (p24 v)
def sd6 (v : Params) : Pol := ((((C (((v 6 0 0) + (v 6 1 0)) - ((v 5 0 0) + (v 5 1 0))) * (1:Pol)) + (C (((v 6 0 1) + (v 6 1 1)) - ((v 5 0 1) + (v 5 1 1))) * (X:Pol))) + (C (((v 6 0 2) + (v 6 1 2)) - ((v 5 0 2) + (v 5 1 2))) * (quad v))) + (C (((v 6 0 4) + (v 6 1 4)) - ((v 5 0 4) + (v 5 1 4))) * (quart v)))
theorem jsd6 (v : Params) : Jet ((quart v).coeff 3) 4 (sd6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
theorem reduce6 (v : Params) : ((l6 v) + (r6 v)) - ((l5 v) + (r5 v)) = (sd6 v) := by
  simp only [l6, r6, l5, r5, sd6, map_add, map_sub]
  ring
theorem j16 (v : Params) : Jet ((quart v).coeff 3) 16 (p16 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
  rw [dropSquare, reduce6]
  exact (Jet.add (Jet.mul (d:=12) (e:=4) (j12 v) (jsd6 v) (by decide) (by decide)) (Jet.sub (Jet.mul (d:=8) (e:=8) (jl6 v) (jr6 v) (by decide) (by decide)) (Jet.mul (d:=8) (e:=8) (jl5 v) (jr5 v) (by decide) (by decide))))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 12 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r7 (v : Params) : Pol := (((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 8 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p28 (v : Params) : Pol := (((p16 v) + (l7 v)) * ((p12 v) + (r7 v)))
theorem j28 (v : Params) : Jet ((quart v).coeff 3) 28 (p28 v) := (Jet.mul (d:=16) (e:=12) (Jet.add (j16 v) (Jet.ofCap (jl7 v).cap (by decide : 12+2 ≤ 16))) (Jet.add (j12 v) (Jet.ofCap (jr7 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 16) * (p16 v))) + (C (v 8 1 24) * (p24 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 24 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 24)) ((j24 v).scale _))
def p56 (v : Params) : Pol := (((p28 v) + (l8 v)) * ((p28 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=28) (e:=28) (Jet.add (j28 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 28))) (Jet.add (j28 v) (Jet.ofCap (jr8 v).cap (by decide : 24+2 ≤ 28))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 28)) (cap_scale _ (j28 v).cap)) (by decide : 28+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path24

namespace Path25
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v)))
theorem cr5 (v : Params) : (r5 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p16 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((quart v) + (r5 v)))
theorem j16 (v : Params) : Jet ((quart v).coeff 3) 16 (p16 v) := (Jet.mul (d:=12) (e:=4) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (quart_jet v) (Jet.ofCap (cr5 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l6 (v : Params) : Pol := ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v))) + (C (v 6 0 12) * (p12 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 12 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r6 (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 8 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p28 (v : Params) : Pol := (((p16 v) + (l6 v)) * ((p12 v) + (r6 v)))
theorem j28 (v : Params) : Jet ((quart v).coeff 3) 28 (p28 v) := (Jet.mul (d:=16) (e:=12) (Jet.add (j16 v) (Jet.ofCap (jl6 v).cap (by decide : 12+2 ≤ 16))) (Jet.add (j12 v) (Jet.ofCap (jr6 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 12 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r7 (v : Params) : Pol := (((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 8 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := ((p16 v) + (l7 v)) * ((p12 v) + (r7 v)) - (p28 v)
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := by
  change Jet _ _ (((p16 v) + (l7 v)) * ((p12 v) + (r7 v)) - ((p16 v) + (l6 v)) * ((p12 v) + (r6 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=16) (e:=8) (j16 v) (Jet.sub (jr7 v) (jr6 v)) (by decide) (by decide)) (Jet.mul (d:=12) (e:=12) (Jet.sub (jl7 v) (jl6 v)) (j12 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=12) (e:=8) (jl7 v).cap (jr7 v).cap) (cap_mul (d:=12) (e:=8) (jl6 v).cap (jr6 v).cap))) (by decide : 20+2 ≤ 24)))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 16) * (p16 v))) + (C (v 8 1 24) * (p24 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 24 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 24)) ((j24 v).scale _))
def p56 (v : Params) : Pol := (((p28 v) + (l8 v)) * ((p28 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=28) (e:=28) (Jet.add (j28 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 28))) (Jet.add (j28 v) (Jet.ofCap (jr8 v).cap (by decide : 24+2 ≤ 28))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 28)) (cap_scale _ (j28 v).cap)) (by decide : 28+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path25

namespace Path28
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := ((((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v))) + (C (v 4 1 4) * (quart v)))
theorem jr4 (v : Params) : Jet ((quart v).coeff 3) 4 (r4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p16 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((p8 v) + (r4 v)))
theorem j16 (v : Params) : Jet ((quart v).coeff 3) 16 (p16 v) := (Jet.mul (d:=8) (e:=8) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (j8 v) (Jet.ofCap (jr4 v).cap (by decide : 4+2 ≤ 8))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v)))
theorem cr5 (v : Params) : (r5 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p20 (v : Params) : Pol := (((p16 v) + (l5 v)) * ((quart v) + (r5 v)))
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := (Jet.mul (d:=16) (e:=4) (Jet.add (j16 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 16))) (Jet.add (quart_jet v) (Jet.ofCap (cr5 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l6 (v : Params) : Pol := ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v))) + (C (v 6 0 16) * (p16 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 16 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def r6 (v : Params) : Pol := ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v))) + (C (v 6 1 16) * (p16 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 16 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def p40 (v : Params) : Pol := (((p20 v) + (l6 v)) * ((p20 v) + (r6 v)))
theorem j40 (v : Params) : Jet ((quart v).coeff 3) 40 (p40 v) := (Jet.mul (d:=20) (e:=20) (Jet.add (j20 v) (Jet.ofCap (jl6 v).cap (by decide : 16+2 ≤ 20))) (Jet.add (j20 v) (Jet.ofCap (jr6 v).cap (by decide : 16+2 ≤ 20))) (by decide) (by decide))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 16) * (p16 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 16 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 16) * (p16 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 16 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def p36 (v : Params) : Pol := ((p20 v) + (l7 v)) * ((p20 v) + (r7 v)) - (p40 v)
theorem j36 (v : Params) : Jet ((quart v).coeff 3) 36 (p36 v) := by
  change Jet _ _ (((p20 v) + (l7 v)) * ((p20 v) + (r7 v)) - ((p20 v) + (l6 v)) * ((p20 v) + (r6 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=20) (e:=16) (j20 v) (Jet.sub (jr7 v) (jr6 v)) (by decide) (by decide)) (Jet.mul (d:=16) (e:=20) (Jet.sub (jl7 v) (jl6 v)) (j20 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=16) (e:=16) (jl7 v).cap (jr7 v).cap) (cap_mul (d:=16) (e:=16) (jl6 v).cap (jr6 v).cap))) (by decide : 32+2 ≤ 36)))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 20) * (p20 v))) + (C (v 8 0 36) * (p36 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 36 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20+2 ≤ 36)) ((j36 v).scale _))
def r8 (v : Params) : Pol := (((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 8 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p56 (v : Params) : Pol := (((p40 v) + (l8 v)) * ((p16 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=40) (e:=16) (Jet.add (j40 v) (Jet.ofCap (jl8 v).cap (by decide : 36+2 ≤ 40))) (Jet.add (j16 v) (Jet.ofCap (jr8 v).cap (by decide : 8+2 ≤ 16))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 36)) (cap_scale _ (j36 v).cap)) (by decide : 36 ≤ 40)) (cap_scale _ (j40 v).cap)) (by decide : 40+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path28

namespace Path29
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := ((((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v))) + (C (v 4 1 4) * (quart v)))
theorem jr4 (v : Params) : Jet ((quart v).coeff 3) 4 (r4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p16 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((p8 v) + (r4 v)))
theorem j16 (v : Params) : Jet ((quart v).coeff 3) 16 (p16 v) := (Jet.mul (d:=8) (e:=8) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (j8 v) (Jet.ofCap (jr4 v).cap (by decide : 4+2 ≤ 8))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v)))
theorem cr5 (v : Params) : (r5 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p20 (v : Params) : Pol := (((p16 v) + (l5 v)) * ((quart v) + (r5 v)))
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := (Jet.mul (d:=16) (e:=4) (Jet.add (j16 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 16))) (Jet.add (quart_jet v) (Jet.ofCap (cr5 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l6 (v : Params) : Pol := ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v))) + (C (v 6 0 16) * (p16 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 16 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def r6 (v : Params) : Pol := ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v))) + (C (v 6 1 16) * (p16 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 16 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def p40 (v : Params) : Pol := (((p20 v) + (l6 v)) * ((p20 v) + (r6 v)))
theorem j40 (v : Params) : Jet ((quart v).coeff 3) 40 (p40 v) := (Jet.mul (d:=20) (e:=20) (Jet.add (j20 v) (Jet.ofCap (jl6 v).cap (by decide : 16+2 ≤ 20))) (Jet.add (j20 v) (Jet.ofCap (jr6 v).cap (by decide : 16+2 ≤ 20))) (by decide) (by decide))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 16) * (p16 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 16 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 16) * (p16 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 16 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def p36 (v : Params) : Pol := ((p20 v) + (l7 v)) * ((p20 v) + (r7 v)) - (p40 v)
theorem j36 (v : Params) : Jet ((quart v).coeff 3) 36 (p36 v) := by
  change Jet _ _ (((p20 v) + (l7 v)) * ((p20 v) + (r7 v)) - ((p20 v) + (l6 v)) * ((p20 v) + (r6 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=20) (e:=16) (j20 v) (Jet.sub (jr7 v) (jr6 v)) (by decide) (by decide)) (Jet.mul (d:=16) (e:=20) (Jet.sub (jl7 v) (jl6 v)) (j20 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=16) (e:=16) (jl7 v).cap (jr7 v).cap) (cap_mul (d:=16) (e:=16) (jl6 v).cap (jr6 v).cap))) (by decide : 32+2 ≤ 36)))
def l8 (v : Params) : Pol := (((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 20) * (p20 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 20 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 20)) ((j20 v).scale _))
def r8 (v : Params) : Pol := ((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 16) * (p16 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 16 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 16)) ((j16 v).scale _))
def p56 (v : Params) : Pol := (((p36 v) + (l8 v)) * ((p20 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=36) (e:=20) (Jet.add (j36 v) (Jet.ofCap (jl8 v).cap (by decide : 20+2 ≤ 36))) (Jet.add (j20 v) (Jet.ofCap (jr8 v).cap (by decide : 16+2 ≤ 20))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 36)) (cap_scale _ (j36 v).cap)) (by decide : 36 ≤ 40)) (cap_scale _ (j40 v).cap)) (by decide : 40+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path29

namespace Path30
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := ((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 4 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p20 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p8 v) + (r5 v)))
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := (Jet.mul (d:=12) (e:=8) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j8 v) (Jet.ofCap (jr5 v).cap (by decide : 4+2 ≤ 8))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := ((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 4 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p16 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p8 v) + (r6 v)) - (p20 v)
theorem j16 (v : Params) : Jet ((quart v).coeff 3) 16 (p16 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p8 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p8 v) + (r5 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=12) (e:=4) (j12 v) (Jet.sub (jr6 v) (jr5 v)) (by decide) (by decide)) (Jet.mul (d:=8) (e:=8) (Jet.sub (jl6 v) (jl5 v)) (j8 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=8) (e:=4) (jl6 v).cap (jr6 v).cap) (cap_mul (d:=8) (e:=4) (jl5 v).cap (jr5 v).cap))) (by decide : 12+2 ≤ 16)))
def l7 (v : Params) : Pol := (((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v))) + (C (v 7 0 16) * (p16 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 16 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 16)) ((j16 v).scale _))
def r7 (v : Params) : Pol := (((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 12) * (p12 v))) + (C (v 7 1 16) * (p16 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 16 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 16)) ((j16 v).scale _))
def p40 (v : Params) : Pol := (((p20 v) + (l7 v)) * ((p20 v) + (r7 v)))
theorem j40 (v : Params) : Jet ((quart v).coeff 3) 40 (p40 v) := (Jet.mul (d:=20) (e:=20) (Jet.add (j20 v) (Jet.ofCap (jl7 v).cap (by decide : 16+2 ≤ 20))) (Jet.add (j20 v) (Jet.ofCap (jr7 v).cap (by decide : 16+2 ≤ 20))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 20) * (p20 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 20 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 20)) ((j20 v).scale _))
def r8 (v : Params) : Pol := ((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 12 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p56 (v : Params) : Pol := (((p40 v) + (l8 v)) * ((p16 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=40) (e:=16) (Jet.add (j40 v) (Jet.ofCap (jl8 v).cap (by decide : 20+2 ≤ 40))) (Jet.add (j16 v) (Jet.ofCap (jr8 v).cap (by decide : 12+2 ≤ 16))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 40)) (cap_scale _ (j40 v).cap)) (by decide : 40+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path30

namespace Path31
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := ((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 4 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p20 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p8 v) + (r5 v)))
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := (Jet.mul (d:=12) (e:=8) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j8 v) (Jet.ofCap (jr5 v).cap (by decide : 4+2 ≤ 8))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := ((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 4 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p16 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p8 v) + (r6 v)) - (p20 v)
theorem j16 (v : Params) : Jet ((quart v).coeff 3) 16 (p16 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p8 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p8 v) + (r5 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=12) (e:=4) (j12 v) (Jet.sub (jr6 v) (jr5 v)) (by decide) (by decide)) (Jet.mul (d:=8) (e:=8) (Jet.sub (jl6 v) (jl5 v)) (j8 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=8) (e:=4) (jl6 v).cap (jr6 v).cap) (cap_mul (d:=8) (e:=4) (jl5 v).cap (jr5 v).cap))) (by decide : 12+2 ≤ 16)))
def l7 (v : Params) : Pol := (((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v))) + (C (v 7 0 16) * (p16 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 16 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 16)) ((j16 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 12) * (p12 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 12 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p36 (v : Params) : Pol := (((p20 v) + (l7 v)) * ((p16 v) + (r7 v)))
theorem j36 (v : Params) : Jet ((quart v).coeff 3) 36 (p36 v) := (Jet.mul (d:=20) (e:=16) (Jet.add (j20 v) (Jet.ofCap (jl7 v).cap (by decide : 16+2 ≤ 20))) (Jet.add (j16 v) (Jet.ofCap (jr7 v).cap (by decide : 12+2 ≤ 16))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 16) * (p16 v))) + (C (v 8 0 20) * (p20 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 20 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16+2 ≤ 20)) ((j20 v).scale _))
def r8 (v : Params) : Pol := (((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 16) * (p16 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 16 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 16)) ((j16 v).scale _))
def p56 (v : Params) : Pol := (((p36 v) + (l8 v)) * ((p20 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=36) (e:=20) (Jet.add (j36 v) (Jet.ofCap (jl8 v).cap (by decide : 20+2 ≤ 36))) (Jet.add (j20 v) (Jet.ofCap (jr8 v).cap (by decide : 16+2 ≤ 20))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 16) * (p16 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 16)) (cap_scale _ (j16 v).cap)) (by decide : 16 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 36)) (cap_scale _ (j36 v).cap)) (by decide : 36+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path31

namespace Path35
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v))) + (C (v 6 0 12) * (p12 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 12 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r6 (v : Params) : Pol := ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v))) + (C (v 6 1 12) * (p12 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 12 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p48 (v : Params) : Pol := (((p24 v) + (l6 v)) * ((p24 v) + (r6 v)))
theorem j48 (v : Params) : Jet ((quart v).coeff 3) 48 (p48 v) := (Jet.mul (d:=24) (e:=24) (Jet.add (j24 v) (Jet.ofCap (jl6 v).cap (by decide : 12+2 ≤ 24))) (Jet.add (j24 v) (Jet.ofCap (jr6 v).cap (by decide : 12+2 ≤ 24))) (by decide) (by decide))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 12 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 12) * (p12 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 12 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p36 (v : Params) : Pol := ((p24 v) + (l7 v)) * ((p24 v) + (r7 v)) - (p48 v)
theorem j36 (v : Params) : Jet ((quart v).coeff 3) 36 (p36 v) := by
  change Jet _ _ (((p24 v) + (l7 v)) * ((p24 v) + (r7 v)) - ((p24 v) + (l6 v)) * ((p24 v) + (r6 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=24) (e:=12) (j24 v) (Jet.sub (jr7 v) (jr6 v)) (by decide) (by decide)) (Jet.mul (d:=12) (e:=24) (Jet.sub (jl7 v) (jl6 v)) (j24 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=12) (e:=12) (jl7 v).cap (jr7 v).cap) (cap_mul (d:=12) (e:=12) (jl6 v).cap (jr6 v).cap))) (by decide : 24+2 ≤ 36)))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 24) * (p24 v))) + (C (v 8 0 36) * (p36 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 36 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24+2 ≤ 36)) ((j36 v).scale _))
def r8 (v : Params) : Pol := ((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 4 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p56 (v : Params) : Pol := (((p48 v) + (l8 v)) * ((p8 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=48) (e:=8) (Jet.add (j48 v) (Jet.ofCap (jl8 v).cap (by decide : 36+2 ≤ 48))) (Jet.add (j8 v) (Jet.ofCap (jr8 v).cap (by decide : 4+2 ≤ 8))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 36)) (cap_scale _ (j36 v).cap)) (by decide : 36 ≤ 48)) (cap_scale _ (j48 v).cap)) (by decide : 48+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path35

namespace Path36
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v))) + (C (v 6 0 12) * (p12 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 12 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r6 (v : Params) : Pol := ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v))) + (C (v 6 1 12) * (p12 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 12 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p48 (v : Params) : Pol := (((p24 v) + (l6 v)) * ((p24 v) + (r6 v)))
theorem j48 (v : Params) : Jet ((quart v).coeff 3) 48 (p48 v) := (Jet.mul (d:=24) (e:=24) (Jet.add (j24 v) (Jet.ofCap (jl6 v).cap (by decide : 12+2 ≤ 24))) (Jet.add (j24 v) (Jet.ofCap (jr6 v).cap (by decide : 12+2 ≤ 24))) (by decide) (by decide))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 12 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * (p12 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 12 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p32 (v : Params) : Pol := ((p24 v) + (l7 v)) * ((p24 v) + (r7 v)) - (p48 v)
def sd7 (v : Params) : Pol := (((((C (((v 7 0 0) + (v 7 1 0)) - ((v 6 0 0) + (v 6 1 0))) * (1:Pol)) + (C (((v 7 0 1) + (v 7 1 1)) - ((v 6 0 1) + (v 6 1 1))) * (X:Pol))) + (C (((v 7 0 2) + (v 7 1 2)) - ((v 6 0 2) + (v 6 1 2))) * (quad v))) + (C (((v 7 0 4) + (v 7 1 4)) - ((v 6 0 4) + (v 6 1 4))) * (quart v))) + (C (((v 7 0 8) + (v 7 1 8)) - ((v 6 0 8) + (v 6 1 8))) * (p8 v)))
theorem jsd7 (v : Params) : Jet ((quart v).coeff 3) 8 (sd7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
theorem reduce7 (v : Params) : ((l7 v) + (r7 v)) - ((l6 v) + (r6 v)) = (sd7 v) := by
  simp only [l7, r7, l6, r6, sd7, map_add, map_sub]
  ring
theorem j32 (v : Params) : Jet ((quart v).coeff 3) 32 (p32 v) := by
  change Jet _ _ (((p24 v) + (l7 v)) * ((p24 v) + (r7 v)) - ((p24 v) + (l6 v)) * ((p24 v) + (r6 v)))
  rw [dropSquare, reduce7]
  exact (Jet.add (Jet.mul (d:=24) (e:=8) (j24 v) (jsd7 v) (by decide) (by decide)) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=12) (e:=12) (jl7 v).cap (jr7 v).cap) (cap_mul (d:=12) (e:=12) (jl6 v).cap (jr6 v).cap))) (by decide : 24+2 ≤ 32)))
def l8 (v : Params) : Pol := (((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := ((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 12 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p56 (v : Params) : Pol := (((p32 v) + (l8 v)) * ((p24 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=32) (e:=24) (Jet.add (j32 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 32))) (Jet.add (j24 v) (Jet.ofCap (jr8 v).cap (by decide : 12+2 ≤ 24))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 32)) (cap_scale _ (j32 v).cap)) (by decide : 32 ≤ 48)) (cap_scale _ (j48 v).cap)) (by decide : 48+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path36

namespace Path37
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v))) + (C (v 6 0 12) * (p12 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 12 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r6 (v : Params) : Pol := ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v))) + (C (v 6 1 12) * (p12 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 12 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p48 (v : Params) : Pol := (((p24 v) + (l6 v)) * ((p24 v) + (r6 v)))
theorem j48 (v : Params) : Jet ((quart v).coeff 3) 48 (p48 v) := (Jet.mul (d:=24) (e:=24) (Jet.add (j24 v) (Jet.ofCap (jl6 v).cap (by decide : 12+2 ≤ 24))) (Jet.add (j24 v) (Jet.ofCap (jr6 v).cap (by decide : 12+2 ≤ 24))) (by decide) (by decide))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 12 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C ((v 6 0 8 + v 6 1 8) - (v 7 0 8)) * (p8 v))) + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * (p12 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 12 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p28 (v : Params) : Pol := ((p24 v) + (l7 v)) * ((p24 v) + (r7 v)) - (p48 v)
def sd7 (v : Params) : Pol := ((((C (((v 7 0 0) + (v 7 1 0)) - ((v 6 0 0) + (v 6 1 0))) * (1:Pol)) + (C (((v 7 0 1) + (v 7 1 1)) - ((v 6 0 1) + (v 6 1 1))) * (X:Pol))) + (C (((v 7 0 2) + (v 7 1 2)) - ((v 6 0 2) + (v 6 1 2))) * (quad v))) + (C (((v 7 0 4) + (v 7 1 4)) - ((v 6 0 4) + (v 6 1 4))) * (quart v)))
theorem jsd7 (v : Params) : Jet ((quart v).coeff 3) 4 (sd7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
theorem reduce7 (v : Params) : ((l7 v) + (r7 v)) - ((l6 v) + (r6 v)) = (sd7 v) := by
  simp only [l7, r7, l6, r6, sd7, map_add, map_sub]
  ring
theorem j28 (v : Params) : Jet ((quart v).coeff 3) 28 (p28 v) := by
  change Jet _ _ (((p24 v) + (l7 v)) * ((p24 v) + (r7 v)) - ((p24 v) + (l6 v)) * ((p24 v) + (r6 v)))
  rw [dropSquare, reduce7]
  exact (Jet.add (Jet.mul (d:=24) (e:=4) (j24 v) (jsd7 v) (by decide) (by decide)) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=12) (e:=12) (jl7 v).cap (jr7 v).cap) (cap_mul (d:=12) (e:=12) (jl6 v).cap (jr6 v).cap))) (by decide : 24+2 ≤ 28)))
def l8 (v : Params) : Pol := (((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := (((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 24) * (p24 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 24 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 24)) ((j24 v).scale _))
def p56 (v : Params) : Pol := (((p28 v) + (l8 v)) * ((p28 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=28) (e:=28) (Jet.add (j28 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 28))) (Jet.add (j28 v) (Jet.ofCap (jr8 v).cap (by decide : 24+2 ≤ 28))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 28)) (cap_scale _ (j28 v).cap)) (by decide : 28 ≤ 48)) (cap_scale _ (j48 v).cap)) (by decide : 48+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path37

namespace Path38
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 8 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p20 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - (p24 v)
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=12) (e:=8) (j12 v) (Jet.sub (jr6 v) (jr5 v)) (by decide) (by decide)) (Jet.mul (d:=8) (e:=12) (Jet.sub (jl6 v) (jl5 v)) (j12 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=8) (e:=8) (jl6 v).cap (jr6 v).cap) (cap_mul (d:=8) (e:=8) (jl5 v).cap (jr5 v).cap))) (by decide : 16+2 ≤ 20)))
def l7 (v : Params) : Pol := (((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v))) + (C (v 7 0 20) * (p20 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 20 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 20)) ((j20 v).scale _))
def r7 (v : Params) : Pol := (((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 12) * (p12 v))) + (C (v 7 1 20) * (p20 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 20 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 20)) ((j20 v).scale _))
def p48 (v : Params) : Pol := (((p24 v) + (l7 v)) * ((p24 v) + (r7 v)))
theorem j48 (v : Params) : Jet ((quart v).coeff 3) 48 (p48 v) := (Jet.mul (d:=24) (e:=24) (Jet.add (j24 v) (Jet.ofCap (jl7 v).cap (by decide : 20+2 ≤ 24))) (Jet.add (j24 v) (Jet.ofCap (jr7 v).cap (by decide : 20+2 ≤ 24))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 20) * (p20 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := ((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 4 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p56 (v : Params) : Pol := (((p48 v) + (l8 v)) * ((p8 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=48) (e:=8) (Jet.add (j48 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 48))) (Jet.add (j8 v) (Jet.ofCap (jr8 v).cap (by decide : 4+2 ≤ 8))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 48) * (p48 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 48)) (cap_scale _ (j48 v).cap)) (by decide : 48+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path38

namespace Path39
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 8 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p20 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - (p24 v)
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=12) (e:=8) (j12 v) (Jet.sub (jr6 v) (jr5 v)) (by decide) (by decide)) (Jet.mul (d:=8) (e:=12) (Jet.sub (jl6 v) (jl5 v)) (j12 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=8) (e:=8) (jl6 v).cap (jr6 v).cap) (cap_mul (d:=8) (e:=8) (jl5 v).cap (jr5 v).cap))) (by decide : 16+2 ≤ 20)))
def l7 (v : Params) : Pol := (((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v))) + (C (v 7 0 20) * (p20 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 20 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 20)) ((j20 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C (v 7 1 12) * (p12 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 12 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p44 (v : Params) : Pol := (((p24 v) + (l7 v)) * ((p20 v) + (r7 v)))
theorem j44 (v : Params) : Jet ((quart v).coeff 3) 44 (p44 v) := (Jet.mul (d:=24) (e:=20) (Jet.add (j24 v) (Jet.ofCap (jl7 v).cap (by decide : 20+2 ≤ 24))) (Jet.add (j20 v) (Jet.ofCap (jr7 v).cap (by decide : 12+2 ≤ 20))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 20) * (p20 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := (((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 8 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p56 (v : Params) : Pol := (((p44 v) + (l8 v)) * ((p12 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=44) (e:=12) (Jet.add (j44 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 44))) (Jet.add (j12 v) (Jet.ofCap (jr8 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 44) * (p44 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 44)) (cap_scale _ (j44 v).cap)) (by decide : 44+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path39

namespace Path40
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 8 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p20 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - (p24 v)
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=12) (e:=8) (j12 v) (Jet.sub (jr6 v) (jr5 v)) (by decide) (by decide)) (Jet.mul (d:=8) (e:=12) (Jet.sub (jl6 v) (jl5 v)) (j12 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=8) (e:=8) (jl6 v).cap (jr6 v).cap) (cap_mul (d:=8) (e:=8) (jl5 v).cap (jr5 v).cap))) (by decide : 16+2 ≤ 20)))
def l7 (v : Params) : Pol := (((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v))) + (C (v 7 0 20) * (p20 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 20 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 20)) ((j20 v).scale _))
def r7 (v : Params) : Pol := (((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 8 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p36 (v : Params) : Pol := (((p24 v) + (l7 v)) * ((p12 v) + (r7 v)))
theorem j36 (v : Params) : Jet ((quart v).coeff 3) 36 (p36 v) := (Jet.mul (d:=24) (e:=12) (Jet.add (j24 v) (Jet.ofCap (jl7 v).cap (by decide : 20+2 ≤ 24))) (Jet.add (j12 v) (Jet.ofCap (jr7 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 20) * (p20 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := ((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 12 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p56 (v : Params) : Pol := (((p36 v) + (l8 v)) * ((p20 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=36) (e:=20) (Jet.add (j36 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 36))) (Jet.add (j20 v) (Jet.ofCap (jr8 v).cap (by decide : 12+2 ≤ 20))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 36) * (p36 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 36)) (cap_scale _ (j36 v).cap)) (by decide : 36+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path40

namespace Path41
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 8 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p20 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - (p24 v)
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=12) (e:=8) (j12 v) (Jet.sub (jr6 v) (jr5 v)) (by decide) (by decide)) (Jet.mul (d:=8) (e:=12) (Jet.sub (jl6 v) (jl5 v)) (j12 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=8) (e:=8) (jl6 v).cap (jr6 v).cap) (cap_mul (d:=8) (e:=8) (jl5 v).cap (jr5 v).cap))) (by decide : 16+2 ≤ 20)))
def l7 (v : Params) : Pol := (((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v))) + (C (v 7 0 20) * (p20 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 20 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 20)) ((j20 v).scale _))
def r7 (v : Params) : Pol := ((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 4 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p32 (v : Params) : Pol := (((p24 v) + (l7 v)) * ((p8 v) + (r7 v)))
theorem j32 (v : Params) : Jet ((quart v).coeff 3) 32 (p32 v) := (Jet.mul (d:=24) (e:=8) (Jet.add (j24 v) (Jet.ofCap (jl7 v).cap (by decide : 20+2 ≤ 24))) (Jet.add (j8 v) (Jet.ofCap (jr7 v).cap (by decide : 4+2 ≤ 8))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 20) * (p20 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := (((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 20) * (p20 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 20 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 20)) ((j20 v).scale _))
def p56 (v : Params) : Pol := (((p32 v) + (l8 v)) * ((p24 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=32) (e:=24) (Jet.add (j32 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 32))) (Jet.add (j24 v) (Jet.ofCap (jr8 v).cap (by decide : 20+2 ≤ 24))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 32)) (cap_scale _ (j32 v).cap)) (by decide : 32+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path41

namespace Path42
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 8 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p20 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - (p24 v)
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=12) (e:=8) (j12 v) (Jet.sub (jr6 v) (jr5 v)) (by decide) (by decide)) (Jet.mul (d:=8) (e:=12) (Jet.sub (jl6 v) (jl5 v)) (j12 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=8) (e:=8) (jl6 v).cap (jr6 v).cap) (cap_mul (d:=8) (e:=8) (jl5 v).cap (jr5 v).cap))) (by decide : 16+2 ≤ 20)))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 12 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r7 (v : Params) : Pol := (((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 8 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p32 (v : Params) : Pol := (((p20 v) + (l7 v)) * ((p12 v) + (r7 v)))
theorem j32 (v : Params) : Jet ((quart v).coeff 3) 32 (p32 v) := (Jet.mul (d:=20) (e:=12) (Jet.add (j20 v) (Jet.ofCap (jl7 v).cap (by decide : 12+2 ≤ 20))) (Jet.add (j12 v) (Jet.ofCap (jr7 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 20) * (p20 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := (((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 20) * (p20 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 20 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 20)) ((j20 v).scale _))
def p56 (v : Params) : Pol := (((p32 v) + (l8 v)) * ((p24 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=32) (e:=24) (Jet.add (j32 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 32))) (Jet.add (j24 v) (Jet.ofCap (jr8 v).cap (by decide : 20+2 ≤ 24))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 32) * (p32 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 32)) (cap_scale _ (j32 v).cap)) (by decide : 32+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path42

namespace Path43
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 8 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p20 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - (p24 v)
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=12) (e:=8) (j12 v) (Jet.sub (jr6 v) (jr5 v)) (by decide) (by decide)) (Jet.mul (d:=8) (e:=12) (Jet.sub (jl6 v) (jl5 v)) (j12 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=8) (e:=8) (jl6 v).cap (jr6 v).cap) (cap_mul (d:=8) (e:=8) (jl5 v).cap (jr5 v).cap))) (by decide : 16+2 ≤ 20)))
def l7 (v : Params) : Pol := (((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v))) + (C (v 7 0 20) * (p20 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 20 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 20)) ((j20 v).scale _))
def r7 (v : Params) : Pol := (((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v)))
theorem cr7 (v : Params) : (r7 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p28 (v : Params) : Pol := (((p24 v) + (l7 v)) * ((quart v) + (r7 v)))
theorem j28 (v : Params) : Jet ((quart v).coeff 3) 28 (p28 v) := (Jet.mul (d:=24) (e:=4) (Jet.add (j24 v) (Jet.ofCap (jl7 v).cap (by decide : 20+2 ≤ 24))) (Jet.add (quart_jet v) (Jet.ofCap (cr7 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 20) * (p20 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 20) * (p20 v))) + (C (v 8 1 24) * (p24 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 24 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20+2 ≤ 24)) ((j24 v).scale _))
def p56 (v : Params) : Pol := (((p28 v) + (l8 v)) * ((p28 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=28) (e:=28) (Jet.add (j28 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 28))) (Jet.add (j28 v) (Jet.ofCap (jr8 v).cap (by decide : 24+2 ≤ 28))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 28)) (cap_scale _ (j28 v).cap)) (by decide : 28+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path43

namespace Path44
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := (((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v))) + (C (v 5 1 8) * (p8 v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 8 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p24 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
theorem j24 (v : Params) : Jet ((quart v).coeff 3) 24 (p24 v) := (Jet.mul (d:=12) (e:=12) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j12 v) (Jet.ofCap (jr5 v).cap (by decide : 8+2 ≤ 12))) (by decide) (by decide))
def l6 (v : Params) : Pol := (((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 8 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r6 (v : Params) : Pol := (((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 8 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def p20 (v : Params) : Pol := ((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - (p24 v)
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := by
  change Jet _ _ (((p12 v) + (l6 v)) * ((p12 v) + (r6 v)) - ((p12 v) + (l5 v)) * ((p12 v) + (r5 v)))
  rw [dropped]
  exact (Jet.add (Jet.add (Jet.mul (d:=12) (e:=8) (j12 v) (Jet.sub (jr6 v) (jr5 v)) (by decide) (by decide)) (Jet.mul (d:=8) (e:=12) (Jet.sub (jl6 v) (jl5 v)) (j12 v) (by decide) (by decide))) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=8) (e:=8) (jl6 v).cap (jr6 v).cap) (cap_mul (d:=8) (e:=8) (jl5 v).cap (jr5 v).cap))) (by decide : 16+2 ≤ 20)))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 12 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r7 (v : Params) : Pol := ((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 4 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p28 (v : Params) : Pol := (((p20 v) + (l7 v)) * ((p8 v) + (r7 v)))
theorem j28 (v : Params) : Jet ((quart v).coeff 3) 28 (p28 v) := (Jet.mul (d:=20) (e:=8) (Jet.add (j20 v) (Jet.ofCap (jl7 v).cap (by decide : 12+2 ≤ 20))) (Jet.add (j8 v) (Jet.ofCap (jr7 v).cap (by decide : 4+2 ≤ 8))) (by decide) (by decide))
def l8 (v : Params) : Pol := ((((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 20) * (p20 v))) + (C (v 8 0 24) * (p24 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 24 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20+2 ≤ 24)) ((j24 v).scale _))
def r8 (v : Params) : Pol := ((((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 20) * (p20 v))) + (C (v 8 1 24) * (p24 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 24 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20+2 ≤ 24)) ((j24 v).scale _))
def p56 (v : Params) : Pol := (((p28 v) + (l8 v)) * ((p28 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=28) (e:=28) (Jet.add (j28 v) (Jet.ofCap (jl8 v).cap (by decide : 24+2 ≤ 28))) (Jet.add (j28 v) (Jet.ofCap (jr8 v).cap (by decide : 24+2 ≤ 28))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 24) * (p24 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 24)) (cap_scale _ (j24 v).cap)) (by decide : 24 ≤ 28)) (cap_scale _ (j28 v).cap)) (by decide : 28+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path44

namespace Path46
def l3 (v : Params) : Pol := (((C (v 3 0 0) * (1:Pol)) + (C (v 3 0 1) * (X:Pol))) + (C (v 3 0 2) * (quad v)))
theorem cl3 (v : Params) : (l3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def r3 (v : Params) : Pol := (((C (v 3 1 0) * (1:Pol)) + (C (v 3 1 1) * (X:Pol))) + (C (v 3 1 2) * (quad v)))
theorem cr3 (v : Params) : (r3 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p8 (v : Params) : Pol := (((quart v) + (l3 v)) * ((quart v) + (r3 v)))
theorem j8 (v : Params) : Jet ((quart v).coeff 3) 8 (p8 v) := (Jet.mul (d:=4) (e:=4) (Jet.add (quart_jet v) (Jet.ofCap (cl3 v) (by decide : 2+2 ≤ 4))) (Jet.add (quart_jet v) (Jet.ofCap (cr3 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l4 (v : Params) : Pol := ((((C (v 4 0 0) * (1:Pol)) + (C (v 4 0 1) * (X:Pol))) + (C (v 4 0 2) * (quad v))) + (C (v 4 0 4) * (quart v)))
theorem jl4 (v : Params) : Jet ((quart v).coeff 3) 4 (l4 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def r4 (v : Params) : Pol := (((C (v 4 1 0) * (1:Pol)) + (C (v 4 1 1) * (X:Pol))) + (C (v 4 1 2) * (quad v)))
theorem cr4 (v : Params) : (r4 v).natDegree ≤ 2 := (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v)))
def p12 (v : Params) : Pol := (((p8 v) + (l4 v)) * ((quart v) + (r4 v)))
theorem j12 (v : Params) : Jet ((quart v).coeff 3) 12 (p12 v) := (Jet.mul (d:=8) (e:=4) (Jet.add (j8 v) (Jet.ofCap (jl4 v).cap (by decide : 4+2 ≤ 8))) (Jet.add (quart_jet v) (Jet.ofCap (cr4 v) (by decide : 2+2 ≤ 4))) (by decide) (by decide))
def l5 (v : Params) : Pol := (((((C (v 5 0 0) * (1:Pol)) + (C (v 5 0 1) * (X:Pol))) + (C (v 5 0 2) * (quad v))) + (C (v 5 0 4) * (quart v))) + (C (v 5 0 8) * (p8 v)))
theorem jl5 (v : Params) : Jet ((quart v).coeff 3) 8 (l5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
def r5 (v : Params) : Pol := ((((C (v 5 1 0) * (1:Pol)) + (C (v 5 1 1) * (X:Pol))) + (C (v 5 1 2) * (quad v))) + (C (v 5 1 4) * (quart v)))
theorem jr5 (v : Params) : Jet ((quart v).coeff 3) 4 (r5 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2+2 ≤ 4)) ((quart_jet v).scale _))
def p20 (v : Params) : Pol := (((p12 v) + (l5 v)) * ((p8 v) + (r5 v)))
theorem j20 (v : Params) : Jet ((quart v).coeff 3) 20 (p20 v) := (Jet.mul (d:=12) (e:=8) (Jet.add (j12 v) (Jet.ofCap (jl5 v).cap (by decide : 8+2 ≤ 12))) (Jet.add (j8 v) (Jet.ofCap (jr5 v).cap (by decide : 4+2 ≤ 8))) (by decide) (by decide))
def l6 (v : Params) : Pol := ((((((C (v 6 0 0) * (1:Pol)) + (C (v 6 0 1) * (X:Pol))) + (C (v 6 0 2) * (quad v))) + (C (v 6 0 4) * (quart v))) + (C (v 6 0 8) * (p8 v))) + (C (v 6 0 12) * (p12 v)))
theorem jl6 (v : Params) : Jet ((quart v).coeff 3) 12 (l6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r6 (v : Params) : Pol := ((((((C (v 6 1 0) * (1:Pol)) + (C (v 6 1 1) * (X:Pol))) + (C (v 6 1 2) * (quad v))) + (C (v 6 1 4) * (quart v))) + (C (v 6 1 8) * (p8 v))) + (C (v 6 1 12) * (p12 v)))
theorem jr6 (v : Params) : Jet ((quart v).coeff 3) 12 (r6 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p40 (v : Params) : Pol := (((p20 v) + (l6 v)) * ((p20 v) + (r6 v)))
theorem j40 (v : Params) : Jet ((quart v).coeff 3) 40 (p40 v) := (Jet.mul (d:=20) (e:=20) (Jet.add (j20 v) (Jet.ofCap (jl6 v).cap (by decide : 12+2 ≤ 20))) (Jet.add (j20 v) (Jet.ofCap (jr6 v).cap (by decide : 12+2 ≤ 20))) (by decide) (by decide))
def l7 (v : Params) : Pol := ((((((C (v 7 0 0) * (1:Pol)) + (C (v 7 0 1) * (X:Pol))) + (C (v 7 0 2) * (quad v))) + (C (v 7 0 4) * (quart v))) + (C (v 7 0 8) * (p8 v))) + (C (v 7 0 12) * (p12 v)))
theorem jl7 (v : Params) : Jet ((quart v).coeff 3) 12 (l7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def r7 (v : Params) : Pol := ((((((C (v 7 1 0) * (1:Pol)) + (C (v 7 1 1) * (X:Pol))) + (C (v 7 1 2) * (quad v))) + (C (v 7 1 4) * (quart v))) + (C (v 7 1 8) * (p8 v))) + (C ((v 6 0 12 + v 6 1 12) - (v 7 0 12)) * (p12 v)))
theorem jr7 (v : Params) : Jet ((quart v).coeff 3) 12 (r7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8+2 ≤ 12)) ((j12 v).scale _))
def p28 (v : Params) : Pol := ((p20 v) + (l7 v)) * ((p20 v) + (r7 v)) - (p40 v)
def sd7 (v : Params) : Pol := (((((C (((v 7 0 0) + (v 7 1 0)) - ((v 6 0 0) + (v 6 1 0))) * (1:Pol)) + (C (((v 7 0 1) + (v 7 1 1)) - ((v 6 0 1) + (v 6 1 1))) * (X:Pol))) + (C (((v 7 0 2) + (v 7 1 2)) - ((v 6 0 2) + (v 6 1 2))) * (quad v))) + (C (((v 7 0 4) + (v 7 1 4)) - ((v 6 0 4) + (v 6 1 4))) * (quart v))) + (C (((v 7 0 8) + (v 7 1 8)) - ((v 6 0 8) + (v 6 1 8))) * (p8 v)))
theorem jsd7 (v : Params) : Jet ((quart v).coeff 3) 8 (sd7 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4+2 ≤ 8)) ((j8 v).scale _))
theorem reduce7 (v : Params) : ((l7 v) + (r7 v)) - ((l6 v) + (r6 v)) = (sd7 v) := by
  simp only [l7, r7, l6, r6, sd7, map_add, map_sub]
  ring
theorem j28 (v : Params) : Jet ((quart v).coeff 3) 28 (p28 v) := by
  change Jet _ _ (((p20 v) + (l7 v)) * ((p20 v) + (r7 v)) - ((p20 v) + (l6 v)) * ((p20 v) + (r6 v)))
  rw [dropSquare, reduce7]
  exact (Jet.add (Jet.mul (d:=20) (e:=8) (j20 v) (jsd7 v) (by decide) (by decide)) (Jet.ofCap ((natDegree_sub_le _ _).trans (max_le (cap_mul (d:=12) (e:=12) (jl7 v).cap (jr7 v).cap) (cap_mul (d:=12) (e:=12) (jl6 v).cap (jr6 v).cap))) (by decide : 24+2 ≤ 28)))
def l8 (v : Params) : Pol := (((((((C (v 8 0 0) * (1:Pol)) + (C (v 8 0 1) * (X:Pol))) + (C (v 8 0 2) * (quad v))) + (C (v 8 0 4) * (quart v))) + (C (v 8 0 8) * (p8 v))) + (C (v 8 0 12) * (p12 v))) + (C (v 8 0 20) * (p20 v)))
theorem jl8 (v : Params) : Jet ((quart v).coeff 3) 20 (l8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 20)) ((j20 v).scale _))
def r8 (v : Params) : Pol := (((((((C (v 8 1 0) * (1:Pol)) + (C (v 8 1 1) * (X:Pol))) + (C (v 8 1 2) * (quad v))) + (C (v 8 1 4) * (quart v))) + (C (v 8 1 8) * (p8 v))) + (C (v 8 1 12) * (p12 v))) + (C (v 8 1 20) * (p20 v)))
theorem jr8 (v : Params) : Jet ((quart v).coeff 3) 20 (r8 v) := (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12+2 ≤ 20)) ((j20 v).scale _))
def p56 (v : Params) : Pol := (((p28 v) + (l8 v)) * ((p28 v) + (r8 v)))
theorem j56 (v : Params) : Jet ((quart v).coeff 3) 56 (p56 v) := (Jet.mul (d:=28) (e:=28) (Jet.add (j28 v) (Jet.ofCap (jl8 v).cap (by decide : 20+2 ≤ 28))) (Jet.add (j28 v) (Jet.ofCap (jr8 v).cap (by decide : 20+2 ≤ 28))) (by decide) (by decide))
def output (v : Params) : Pol := ((((((((((C (v 9 0 0) * (1:Pol)) + (C (v 9 0 1) * (X:Pol))) + (C (v 9 0 2) * (quad v))) + (C (v 9 0 4) * (quart v))) + (C (v 9 0 8) * (p8 v))) + (C (v 9 0 12) * (p12 v))) + (C (v 9 0 20) * (p20 v))) + (C (v 9 0 28) * (p28 v))) + (C (v 9 0 40) * (p40 v))) + (C (v 9 0 56) * (p56 v)))
theorem identity (v : Params) : (output v).coeff 55 = 14*(quart v).coeff 3*(output v).coeff 56 :=
  readSlope (Jet.add (Jet.ofCap (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_add (le_trans (cap_scale _ (natDegree_one.le)) (by decide : 0 ≤ 1)) (cap_scale _ natDegree_X_le)) (by decide : 1 ≤ 2)) (cap_scale _ (quad_cap v))) (by decide : 2 ≤ 4)) (cap_scale _ (quart_jet v).cap)) (by decide : 4 ≤ 8)) (cap_scale _ (j8 v).cap)) (by decide : 8 ≤ 12)) (cap_scale _ (j12 v).cap)) (by decide : 12 ≤ 20)) (cap_scale _ (j20 v).cap)) (by decide : 20 ≤ 28)) (cap_scale _ (j28 v).cap)) (by decide : 28 ≤ 40)) (cap_scale _ (j40 v).cap)) (by decide : 40+2 ≤ 56)) ((j56 v).scale _))
#print axioms identity
end Path46

end
end MF25.ChapterSix.HistoryJets
