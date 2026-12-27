import FirstPeakSixRead
import FirstPeakTieAffine
import FirstPoleQTerms

/-! Two finite constant shifts represent the chart at infinity. The ninth and seventh triangular operations are retained. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
variable {R : Type} [CommRing R] [Algebra ℚ R]
def chosen (w : RowInput R) (c : R) := {w with c:=c}

def mix (i : Fin 11) (z t u : R) :=
  if i.val<4 then t else u+(z-1)*t

def crossing (mode : Bool) (Y : R[X]) (w : RowInput R) (a p z : R) (i : Fin 11) :=
  mix i z (piece mode Y (chosen w 0) a p i) (piece mode Y (chosen w 1) a p i)

def Mixed (d f : Division R) (z : R) :=
  ∀ i : ℕ, i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3 →
    f.projected i+(z-1)*d.projected i=0

omit [Algebra ℚ R] in
theorem mixed_vector (d f : Division R) (a z : R) (h : d.V=f.V) :
    Mixed d f z ↔ ∀ i : Fin 11, 4 ≤ i.val → f.vector a i+(z-1)*d.vector a i=0 := by
  have n : f.ninth+(z-1)*d.ninth =
      (f.projected 9+(z-1)*d.projected 9)-f.A*(f.projected 11+(z-1)*d.projected 11) := by
    rw [Division.ninth,Division.ninth,Division.A,Division.A,h]
    ring
  have s : f.seventh+(z-1)*d.seventh =
      (f.projected 7+(z-1)*d.projected 7)-f.A*(f.ninth+(z-1)*d.ninth)-
      f.B*(f.projected 10+(z-1)*d.projected 10)-f.V.coeff 4*(f.projected 11+(z-1)*d.projected 11) := by
    simp only [Division.seventh,Division.A,Division.B,h]
    ring
  constructor
  · intro e i hi
    have hn : f.ninth+(z-1)*d.ninth=0 := by
      rw [n,e 9 (by decide),e 11 (by decide),mul_zero,sub_zero]
    have hs : f.seventh+(z-1)*d.seventh=0 := by
      rw [s,e 7 (by decide),hn,e 10 (by decide),e 11 (by decide),mul_zero,mul_zero,mul_zero,
        sub_zero,sub_zero,sub_zero]
    fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact e 11 (by decide)
    · exact e 10 (by decide)
    · exact hn
    · exact hs
    · exact e 6 (by decide)
    · exact e 5 (by decide)
    exact e 3 (by decide)
  intro e i hi
  have q : f.projected 11+(z-1)*d.projected 11=0 := e 4 (by decide)
  have r : f.projected 10+(z-1)*d.projected 10=0 := e 5 (by decide)
  have m : f.ninth+(z-1)*d.ninth=0 := e 6 (by decide)
  have t : f.seventh+(z-1)*d.seventh=0 := e 7 (by decide)
  rw [s,m,q,r,mul_zero,mul_zero,mul_zero,sub_zero,sub_zero,sub_zero] at t
  rw [n,q,mul_zero,sub_zero] at m
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact q
  · exact r
  · exact m
  · exact t
  · exact e 8 (by decide)
  · exact e 9 (by decide)
  exact e 10 (by decide)

theorem crossing_iff (mode : Bool) (Y : R[X]) (w : RowInput R) (a p z : R) :
    (∀ i, crossing mode Y w a p z i=0) ↔
      (∀ i : Fin 11, i.val<4 → piece mode Y (chosen w 0) a p i=0) ∧
      Mixed (trial Y (chosen w 0) p) (trial Y (chosen w 1) p) z := by
  let e := if mode then a else 0
  have lo (i : Fin 11) (h : 4 ≤ i.val) (c : R) :
      piece mode Y (chosen w c) a p i=(trial Y (chosen w c) p).vector e i := by
    cases mode
    · change (if i.val≤1 then _ else if 4 ≤ i.val then equations Y (chosen w c) 0 p i else 0)=_
      rw [ite_eq_right (by omega),ite_eq_left h]
      rfl
    rfl
  rw [mixed_vector (trial Y (chosen w 0) p) (trial Y (chosen w 1) p) e z rfl]
  constructor
  · intro h
    constructor
    · intro i hi
      simpa only [crossing,mix,ite_eq_left hi] using h i
    intro i hi
    simpa only [crossing,mix,ite_eq_right (not_lt.mpr hi),lo i hi] using h i
  rintro ⟨u,v⟩ i
  rw [crossing,mix]
  split
  · exact u i ‹_›
  rename_i hi
  rw [lo i (le_of_not_gt hi),lo i (le_of_not_gt hi)]
  exact v i (le_of_not_gt hi)

#print axioms mixed_vector
#print axioms crossing_iff
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Changing the constant leaves the high quotient rows fixed. The four triangular high projections and three remaining rows are affine. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Tail
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {Y : K[X]} {w : RowInput K} (h : Model v Y w)
include h

theorem reciprocal_shift {e : K} (he : e*w.x=1) (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
    let d (c : K) := trial Y (stub w w.t c w.s w.r) (entry Y w)
    (d 0).rev e j=(d w.c).rev e j := by
  have u := Constant.reciprocal_eq h.center (chosen w 0) (e:=e) he j (by omega)
  have r := Constant.reciprocal_eq h.center w he j (by omega)
  have q : (secS Y (Constant.seed (chosen w 0))).coeff j=(secS Y (Constant.seed w)).coeff j := by
    rw [cubic_shift h.center _ j hj,cubic_shift h.center (Constant.seed w) j hj]
    rfl
  rw [q,←r] at u
  dsimp only
  rw [trial,trial,original_prefix h.center,original_prefix h.center]
  exact u

theorem above (hf : w.f≠0) (mode : Bool) (a : K)
    (eq : if mode then a*w.x=1 else a=w.x) (i : Fin 11) (hi : i.val<4) :
    piece mode Y (stub w w.t 0 w.s w.r) a (entry Y w) i=0 := by
  have sol := actual h hf mode a eq i
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|i2|i3
  · cases mode <;> exact sol
  · cases mode <;> exact sol
  · subst i
    cases mode
    · rfl
    change a*w.x=1 at eq
    let d (c : K) := trial Y (stub w w.t c w.s w.r) (entry Y w)
    change w.f*(d 0).rev a 5-w.g*(d 0).rev a 6=0
    have m : (d 0).rev a 5=(d w.c).rev a 5 := reciprocal_shift h eq 5 (by decide)
    have n : (d 0).rev a 6=(d w.c).rev a 6 := reciprocal_shift h eq 6 (by decide)
    rw [m,n]
    exact sol
  subst i
  cases mode
  · rfl
  change a*w.x=1 at eq
  let d (c : K) := trial Y (stub w w.t c w.s w.r) (entry Y w)
  change w.f*((d 0).rev a 3-(d 0).k*(d 0).rev a 5-(d 0).l*(d 0).rev a 6)-
    ((d 0).J-(d 0).P)*(d 0).rev a 6=0
  have m (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
      (d 0).rev a j=(d w.c).rev a j := reciprocal_shift h eq j hj
  rw [m 3 (by decide),m 5 (by decide),m 6 (by decide)]
  exact sol

theorem projection_shift (c : K) (i : ℕ)
    (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
    let d := Tie.point Y w
    (trial Y (stub w w.t c w.s w.r) (entry Y w)).projected i=
      d.projected i+c*(coefficient d i+(if i=3 then w.t*entry Y w else 0)) := by
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  have ok : SectionOK Y w T := sectionT_ok h.center w
  have hv : Centered V 8 := v_top h.center ok.cent
  have hw : Centered W 4 := w_top h.center ok.cent
  have hl : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound h.center ok.cent))
      ok.L7 (by decide)
  have eq : cut V i (main T V W L P (Y%ₘT) w.t c w.s w.r)=
      cut V i (main T V W L P (Y%ₘT) w.t 0 w.s w.r)+c*
        (cut V i (delta V L P w.t w.s w.r)+(if i=3 then w.t*P.coeff 11 else 0)) := by
    by_cases e : i=3
    · subst i
      rw [ite_eq_left rfl]
      exact main_cut_three _ _ _ _ _ _ _ hv hw
    rw [ite_eq_right e,add_zero]
    exact main_cut _ _ _ _ _ _ _ _ (by omega) hv hw
  have val (k : K) :
      main T V W L P (Y%ₘT) w.t k w.s w.r = Y%ₘdFactor T W w.t k w.s w.r :=
    h.main_value k
  rw [val,val,delta_cut _ _ _ _ _ (by omega) hv hl] at eq
  rw [trial,original_prefix h.center]
  exact eq

theorem cross_actual (hf : w.f≠0) (mode : Bool) (a z : K) (hz : z*w.c=1)
    (eq : if mode then a*w.x=1 else a=w.x) :
    ∀ i, crossing mode Y (stub w w.t 0 w.s w.r) a (entry Y w) z i=0 := by
  rw [crossing_iff]
  refine ⟨above h hf mode a eq,?_⟩
  intro i hi
  change (trial Y (stub w w.t 1 w.s w.r) (entry Y w)).projected i+
    (z-1)*(trial Y (stub w w.t 0 w.s w.r) (entry Y w)).projected i=0
  rw [projection_shift h 1 i hi,projection_shift h 0 i hi]
  have g := Tie.affine h i hi
  dsimp only at g
  linear_combination -z*g-(coefficient (Tie.point Y w) i+
    (if i=3 then w.t*entry Y w else 0))*hz

#print axioms reciprocal_shift
#print axioms above
#print axioms projection_shift
#print axioms cross_actual
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
