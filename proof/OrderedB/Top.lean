module

public import OrderedB.Center

/-! The two leading output coefficients of the uncentered raw map. The low additions can be arbitrary. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial Rank32
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {R : Type*} [CommRing R] {m n : ℕ} {p q : R[X]} {a b : R}

structure Head (p : R[X]) (n : ℕ) (a : R) : Prop where
  monic : p.Monic
  deg : p.natDegree = n
  sub : p.nextCoeff = a

lemma Head.mul (hp : Head p m a) (hq : Head q n b) :
    Head (p*q) (m+n) (a+b) := by
  refine ⟨hp.monic.mul hq.monic,?_,?_⟩
  · rw [hp.monic.natDegree_mul hq.monic,hp.deg,hq.deg]
  · rw [hp.monic.nextCoeff_mul hq.monic,hp.sub,hq.sub]

lemma Head.step (hp : Head p m a) (hq : Head q n b) (hlt : n + 1 < m) (r : R) :
    Head (p + C r * q) m a := by
  have hh : (C r * q).natDegree + 1 < m :=
    (Nat.succ_le_succ ((natDegree_C_mul_le r q).trans hq.deg.le)).trans_lt hlt
  have hd := degree_lt_degree (show (C r * q).natDegree < p.natDegree by rw [hp.deg]; omega)
  have hx := (natDegree_add_eq_left_of_degree_lt hd).trans hp.deg
  refine ⟨hp.monic.add_of_left hd,hx,?_⟩
  rw [nextCoeff_of_natDegree_pos (by omega : 0 < (p+C r*q).natDegree),hx,coeff_add,
    coeff_eq_zero_of_natDegree_lt (show (C r*q).natDegree < m-1 by omega),add_zero]
  have h := hp.sub
  rw [nextCoeff_of_natDegree_pos (show 0 < p.natDegree by have := hp.deg; omega),hp.deg] at h
  exact h

variable [Nontrivial R]

lemma Head.quadratic (r : R) : Head ((X*X : R[X]) + C r * X) 2 r := by
  have h : ((X*X : R[X]) + C r * X) = (X+C r)*X := by ring
  have hx : Head (X : R[X]) 1 0 := ⟨monic_X,natDegree_X,by
    rw [nextCoeff_of_natDegree_pos (by simp : 0 < (X : R[X]).natDegree),natDegree_X]
    simp⟩
  have ha : Head (X+C r) 1 r := ⟨monic_X_add_C _,natDegree_X_add_C _,by simp⟩
  rw [h]
  simpa only [add_zero] using ha.mul hx

lemma wire_top (w : Fin 35 → R) :
    let y := wire .product20 (fun i => C (w i)) X
    y.coeff 32 = w 34 ∧ y.coeff 31 = w 34 * (8 * (w 0 + w 1)) := by
  let a := (X*X : R[X])
  let b := (a+C (w 0)*X)*(a+C (w 1)*X)
  let c := (b+C (w 2)*X+C (w 3)*a)*(b+C (w 4)*X+C (w 5)*a)
  let d := (b+C (w 6)*X+C (w 7)*a)*(c+C (w 8)*X+C (w 9)*a+C (w 10)*b)
  let e := (c+C (w 11)*X+C (w 12)*a+C (w 13)*b)*
    (d+C (w 14)*X+C (w 15)*a+C (w 16)*b+C (w 17)*c)
  let f := (d+C (w 18)*X+C (w 19)*a+C (w 20)*b+C (w 21)*c)*
    (e+C (w 22)*X+C (w 23)*a+C (w 24)*b+C (w 25)*c+C (w 26)*d)
  let l := C (w 27)+C (w 28)*X+C (w 29)*a+C (w 30)*b+C (w 31)*c+C (w 32)*d+C (w 33)*e
  have hx : Head (X : R[X]) 1 0 := ⟨monic_X,natDegree_X,by
    rw [nextCoeff_of_natDegree_pos (by simp : 0 < (X : R[X]).natDegree),natDegree_X]
    simp⟩
  have ha : Head a 2 (0+0) := hx.mul hx
  have hb : Head b 4 (w 0+w 1) := (Head.quadratic _).mul (Head.quadratic _)
  have hc : Head c 8 _ :=
    ((hb.step hx (by decide) _).step ha (by decide) _).mul
      ((hb.step hx (by decide) _).step ha (by decide) _)
  have hd : Head d 12 _ :=
    ((hb.step hx (by decide) _).step ha (by decide) _).mul
      (((hc.step hx (by decide) _).step ha (by decide) _).step hb (by decide) _)
  have he : Head e 20 _ :=
    (((hc.step hx (by decide) _).step ha (by decide) _).step hb (by decide) _).mul
      ((((hd.step hx (by decide) _).step ha (by decide) _).step hb (by decide) _).step hc (by decide) _)
  have hf : Head f 32 _ :=
    ((((hd.step hx (by decide) _).step ha (by decide) _).step hb (by decide) _).step hc (by decide) _).mul
      (((((he.step hx (by decide) _).step ha (by decide) _).step hb (by decide) _).step hc (by decide) _).step hd (by decide) _)
  have htop : f.coeff 32 = 1 := hf.deg ▸ hf.monic.coeff_natDegree
  have hn : f.coeff 31 = 8 * (w 0 + w 1) := by
    have h := hf.sub
    rw [nextCoeff_of_natDegree_pos (by rw [hf.deg]; decide),hf.deg] at h
    change f.coeff (32-1) = _
    rw [h]
    ring
  have hl : l.natDegree ≤ 20 := by
    unfold l
    repeat' apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (ha.deg.le.trans (by decide))
    · exact (natDegree_C_mul_le _ _).trans (hb.deg.le.trans (by decide))
    · exact (natDegree_C_mul_le _ _).trans (hc.deg.le.trans (by decide))
    · exact (natDegree_C_mul_le _ _).trans (hd.deg.le.trans (by decide))
    · exact (natDegree_C_mul_le _ _).trans he.deg.le
  change (l+C (w 34)*f).coeff 32 = w 34 ∧ (l+C (w 34)*f).coeff 31 = _
  constructor
  · rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by decide : 20<32)),
      coeff_C_mul,htop,mul_one,zero_add]
  · rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by decide : 20<31)),
      coeff_C_mul,hn,zero_add]

theorem raw_top (w : Slots R) :
    (raw w).coeff 32 = w 32 ∧ (raw w).coeff 31 = w 32 * (8 * w 0) := by
  rw [raw_wire]
  have h := wire_top (coefficients w 0 1)
  change _ ∧ _ = w 32 * (8 * (w 0 + 0)) at h
  rwa [add_zero] at h

end
end MultiplicationBudget.OrderedB
