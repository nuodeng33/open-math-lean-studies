import Std

/-!
Scalar arithmetic behind the occupied-axis test in notes 109, 111, 113.
No geometry, Fourier transform or asymptotic hypotheses are encoded in this file.
-/
namespace Kummer.Occupied

theorem sqNN (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · exact Rat.pow_nonneg h
  · have h' : 0 ≤ -x := by grind
    have e : (-x)^2 = x^2 := by grind
    exact e ▸ Rat.pow_nonneg (n := 2) h'

def gain (A B C t : Rat) := A*t^2 + B*t - C

theorem complete (A B C t : Rat) :
    (-4*A)*gain A B C t + (2*A*t+B)^2 = B^2 + 4*A*C := by
  unfold gain
  grind

theorem witness {A B C : Rat} (hb : 0 < B) (hc : 0 ≤ C)
    (h : 0 < B^2 + 4*A*C) : ∃ t : Rat, 0 < t ∧ 0 < gain A B C t := by
  by_cases ha : 0 ≤ A
  · let t := (C+1)/B
    have h1 : 0 < C+1 := by grind
    have h2 : 0 < t := by
      rw [show t=(C+1)/B from rfl, Rat.div_def]
      exact Rat.mul_pos h1 (Rat.inv_pos.mpr hb)
    refine ⟨t, h2, ?_⟩
    have he : t*B=C+1 := Rat.div_mul_cancel (by grind)
    have hz := Rat.mul_nonneg ha (sqNN t)
    unfold gain
    grind
  · let t := B/(-2*A)
    have h1 : 0 < -2*A := by grind
    have h2 : 0 < t := by
      rw [show t=B/(-2*A) from rfl, Rat.div_def]
      exact Rat.mul_pos hb (Rat.inv_pos.mpr h1)
    refine ⟨t,h2,?_⟩
    have he : t*(-2*A)=B := Rat.div_mul_cancel (by grind)
    have hq : 2*A*t+B=0 := by grind
    have hz := complete A B C t
    rw [hq] at hz
    apply Classical.byContradiction
    intro hh
    have hf : 0 ≤ -gain A B C t := by grind
    have hn := Rat.mul_nonneg (show 0 ≤ -4*A by grind) hf
    grind

theorem necessary {A B C : Rat} (hb : 0 < B) (hc : 0 ≤ C)
    (h : ∀ t : Rat, 0 < t → gain A B C t ≤ 0) :
    B^2 ≤ 4*(-A)*C := by
  apply Classical.byContradiction
  intro hn
  have hd : 0 < B^2 + 4*A*C := by grind
  obtain ⟨t, ht, hg⟩ := witness hb hc hd
  have he := h t ht
  grind

theorem criterion {A B C : Rat} (hb : 0 < B) (hc : 0 ≤ C) :
    (∃ t : Rat, 0 < t ∧ 0 < gain A B C t) ↔ 0 < B^2+4*A*C := by
  refine ⟨?_, witness hb hc⟩
  rintro ⟨t,ht,hg⟩
  by_cases ha : 0 ≤ A
  · have hh := Rat.mul_pos hb hb
    have hn := Rat.mul_nonneg ha hc
    grind
  · have hz := complete A B C t
    have hh := Rat.mul_pos (show 0 < -4*A by grind) hg
    have hn := sqNN (2*A*t+B)
    grind


structure Axis where
  r : Rat
  w : Rat

abbrev len (L : List Axis) : Rat := L.length

def sum (L : List Axis) (f : Axis → Rat) := (L.map f).sum

def R₁ (L : List Axis) := sum L (fun p => p.r)
def R₂ (L : List Axis) := sum L (fun p => p.r^2)
def RW (L : List Axis) := sum L (fun p => p.r*p.w)
def spread (L : List Axis) (v : Rat) := sum L (fun p => (p.r-v)^2)
def size (L : List Axis) (E : Rat) := sum L (fun p => p.r*(p.w+E))

theorem spreadEq (L : List Axis) (v : Rat) :
    spread L v = R₂ L - 2*v*R₁ L + len L*v^2 := by
  induction L with
  | nil =>
    simp [spread, R₁, R₂, len, sum]
    grind
  | cons a L ih =>
    simp only [spread, R₁, R₂, len, sum, List.map_cons, List.sum_cons,
               List.length_cons, Rat.natCast_add] at ih ⊢
    grind

theorem sizeEq (L : List Axis) (E : Rat) :
    size L E = RW L + E*R₁ L := by
  induction L with
  | nil =>
    simp [size, RW, R₁, sum]
    grind
  | cons a L ih =>
    simp only [size, RW, R₁, sum, List.map_cons, List.sum_cons] at ih ⊢
    grind

theorem sum_nn (L : List Axis) (f : Axis → Rat) (h : ∀ p ∈ L, 0 ≤ f p) : 0 ≤ sum L f := by
  induction L with
  | nil => simp [sum]
  | cons p L ih =>
    have hs := h p List.mem_cons_self
    have hL := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    exact Rat.add_nonneg hs hL

theorem sum_np (L : List Axis) (f : Axis → Rat) (h : ∀ p ∈ L, f p ≤ 0) : sum L f ≤ 0 := by
  induction L with
  | nil => simp [sum]
  | cons p L ih =>
    have hs := h p List.mem_cons_self
    have hL := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    have e : sum (p :: L) f = f p + sum L f := rfl
    rw [e]
    grind

def price (a b m τ t : Rat) (p : Axis) :=
  gain (-a-2*p.r*p.w) (m*(8+b-2*p.r^2)) (2*τ*p.r) t

theorem total (L : List Axis) (a b m τ t : Rat) :
    sum L (price a b m τ t) =
    gain (-len L*a-2*RW L) (m*(len L*(8+b)-2*R₂ L)) (2*τ*R₁ L) t := by
  induction L with
  | nil =>
    simp [R₁,R₂,RW, sum, len, gain]
    grind
  | cons p L ih =>
    simp only [R₁, R₂, RW, len, sum, price, gain, List.map_cons, List.sum_cons,
               List.length_cons, Rat.natCast_add] at ih ⊢
    grind

theorem balance (L : List Axis) (E m τ t v : Rat) (hl : len L = 14) (hr : R₁ L = 14*v) :
    sum L (price (E*R₁ L-RW L) (R₂ L) m τ t) =
       14*gain (-26*E*v) (m*(8+12*v^2)) (2*τ*v) t
         + 12*t^2*size L E + 12*m*t*spread L v := by
  rw [total, sizeEq, spreadEq, hl, hr]
  unfold gain
  grind

theorem select (L : List Axis) (E m τ v : Rat)
    (hm : 0 < m) (ht : 0 ≤ τ) (hv : 0 ≤ v)
    (hl : len L = 14) (hr : R₁ L = 14*v)
    (had : ∀ p ∈ L, 0 ≤ p.r ∧ -E ≤ p.w)
    (h : 208*E*τ*v^2 < m^2*(8+12*v^2)^2) :
    ∃ t : Rat, 0 < t ∧ ∃ p ∈ L, 0 < price (E*R₁ L-RW L) (R₂ L) m τ t p := by
  have hn := sqNN v
  have hb : 0 < m*(8+12*v^2) := Rat.mul_pos hm (by grind)
  have hc := Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat) ≤ 2 by decide) ht) hv
  have hd : 0 < (m*(8+12*v^2))^2 + 4*(-26*E*v)*(2*τ*v) := by grind
  obtain ⟨t,tpos,hg⟩ := witness hb hc hd
  refine ⟨t,tpos,?_⟩
  apply Classical.byContradiction
  intro hbad
  have hz : 0 ≤ size L E := by
    apply sum_nn
    intro p hp
    obtain ⟨hrp,hwp⟩ := had p hp
    exact Rat.mul_nonneg hrp (by grind)
  have hs : 0 ≤ spread L v := sum_nn _ _ (fun p _ => sqNN (p.r-v))
  have hz' := Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat) ≤ 12 by decide) (sqNN t)) hz
  have hs' := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat) ≤ 12 by decide)
    (show 0 ≤ m by grind)) (show 0 ≤ t by grind)) hs
  have hg' := balance L E m τ t v hl hr
  have hnp : sum L (price (E*R₁ L-RW L) (R₂ L) m τ t) ≤ 0 := by
    apply sum_np
    intro p hp
    apply Classical.byContradiction
    intro hneg
    exact hbad ⟨p,hp,by grind⟩
  grind

theorem floor (L : List Axis) (E m τ v : Rat)
    (hm : 0 < m) (ht : 0 ≤ τ) (hv : 0 ≤ v)
    (hl : len L = 14) (hr : R₁ L = 14*v)
    (had : ∀ p ∈ L, 0 ≤ p.r ∧ -E ≤ p.w)
    (h : ∀ t : Rat, 0 < t → ∀ p ∈ L, price (E*R₁ L-RW L) (R₂ L) m τ t p ≤ 0) :
    m^2*(8+12*v^2)^2 ≤ 208*E*τ*v^2 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨t,ht',p,hp,hg⟩ := select L E m τ v hm ht hv hl hr had (by grind)
  have hh := h t ht' p hp
  grind


/-- A cross coefficient at a zero-cost direction must vanish. -/
theorem nullCross {A B : Rat} (h : ∀ v : Rat, A+B*v ≤ 0) :
    B = 0 := by
  apply Classical.byContradiction
  intro hb
  have he := Rat.div_mul_cancel (a:=1-A) hb
  have hn := h ((1-A)/B)
  grind

/-- Scalar Schur complement. The outer control may depend on a full matrix. -/
theorem joint {A B C : Rat} (hc : 0 < C) :
    (∀ t : Rat, A+B*t-C*t^2 ≤ 0) ↔ B^2 + 4*A*C ≤ 0 := by
  constructor
  · intro h
    let t := B/(2*C)
    have hh := Rat.mul_le_mul_of_nonneg_left (h t) (show 0 ≤ 4*C by grind)
    have h1 : t*(2*C)=B := Rat.div_mul_cancel (by grind)
    have h2 : (2*C*t-B)^2=0 := by grind
    grind
  · intro h t
    have hh := sqNN (2*C*t-B)
    have hp : 0 < 4*C := by grind
    have hz : 4*C*(A+B*t-C*t^2) ≤ 4*C*0 := by grind
    exact Rat.le_of_mul_le_mul_left hz hp

#print axioms sqNN
#print axioms complete
#print axioms witness
#print axioms necessary
#print axioms criterion
#print axioms spreadEq
#print axioms sizeEq
#print axioms sum_nn
#print axioms sum_np
#print axioms total
#print axioms balance
#print axioms select
#print axioms floor
#print axioms nullCross
#print axioms joint
end Kummer.Occupied
