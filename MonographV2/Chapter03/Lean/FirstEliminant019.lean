import FirstUpper019
import Mathlib.Data.Fin.VecNotation
import FirstBoundary019
import FirstReduce019

/-! Translation of the last six original generators along a line in t and c.
The two powers are read from the packed terms. The weight test discards
no higher terms and checks all terms at the cutoff explicitly. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
variable {K : Type} [Field K]

def multiplicity (i : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,j,k => (if i=j then k%32 else 0) + multiplicity i n (j+1) (k/32)
def wt (k : ℕ) := multiplicity 6 10 0 k
def wc (k : ℕ) := multiplicity 9 10 0 k
def below (d k : ℕ) := decide (wt k+wc k < d)
def leader (d : ℕ) (p : Terms) := p.filter fun t => !(below d t.1)

def units (z : ℕ → K) (i : ℕ) := if i=6 ∨ i=9 then 1 else z i
def line (z : ℕ → K) (b k t : K) (i : ℕ) :=
  if i=6 then t else if i=9 then b+k*t else z i

theorem mono_line (z : ℕ → K) (b k t : K) :
    ∀ m j n, evalMKey (line z b k t) m j n =
      evalMKey (units z) m j n * t^multiplicity 6 m j n * (b+k*t)^multiplicity 9 m j n
  | 0,_,_ => by simp [evalMKey,multiplicity]
  | m+1,j,n => by
    change line z b k t j ^ (n%32) * evalMKey (line z b k t) m (j+1) (n/32) =
      (units z j ^ (n%32) * evalMKey (units z) m (j+1) (n/32)) * _ * _
    rw [mono_line z b k t m _ _,multiplicity,multiplicity,pow_add,pow_add]
    by_cases h : j=6
    · subst j
      simp [line,units]
      ring
    by_cases h' : j=9
    · subst j
      simp [line,units]
      ring
    simp [line,units,h,h',Ne.symm h,Ne.symm h']
    ring

theorem peel (z : ℕ → K) (b k t : K) (p : Terms) (d : ℕ) :
    evalSPoly 10 (line z b k t) p =
      evalSPoly 10 (line z b k t) (p.filter fun a => below d a.1) +
      evalSPoly 10 (line z b k t) (leader d p) := by
  induction p with
  | nil => simp [evalSPoly,leader]
  | cons a p ih =>
    obtain ⟨n,c⟩ := a
    unfold leader at *
    cases h : below d n <;>
      simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,
        ite_false,evalSPoly,ih] <;> ring

theorem low_linear (z : ℕ → K) (b k : K) (p : Terms) :
    ∃ a c : K, ∀ t : K, evalSPoly 10 (line z b k t) (p.filter fun v => below 2 v.1)=c+a*t := by
  induction p with
  | nil => exact ⟨0,0,by simp [evalSPoly]⟩
  | cons v p ih =>
    obtain ⟨n,j⟩ := v
    obtain ⟨a,c,h⟩ := ih
    by_cases hn : below 2 n=true
    · simp only [List.filter_cons,hn,ite_true,evalSPoly,h,mono_line]
      have ht : wt n+wc n<2 := of_decide_eq_true hn
      let P := (j:K)*evalMKey (units z) 10 0 n
      have hh : (wt n=0 ∧ wc n=0) ∨ (wt n=1 ∧ wc n=0) ∨ (wt n=0 ∧ wc n=1) := by omega
      unfold wt wc at hh
      rcases hh with h0|h1|h2
      · exact ⟨a,c+P,by intro t;rw [h0.1,h0.2];unfold P;ring⟩
      · exact ⟨a+P,c,by intro t;rw [h1.1,h1.2];unfold P;ring⟩
      · exact ⟨a+P*k,c+P*b,by intro t;rw [h2.1,h2.2];unfold P;ring⟩
    · exact ⟨a,c,by simpa only [List.filter_cons,hn,Bool.false_eq_true,ite_false] using h⟩

theorem low_quadratic (z : ℕ → K) (b k : K) (p : Terms) :
    ∃ a c e : K, ∀ t : K,
      evalSPoly 10 (line z b k t) (p.filter fun v => below 3 v.1)=c+a*t+e*t^2 := by
  induction p with
  | nil => exact ⟨0,0,0,by simp [evalSPoly]⟩
  | cons v p ih =>
    obtain ⟨n,j⟩ := v
    obtain ⟨a,c,e,h⟩ := ih
    by_cases hn : below 3 n=true
    · simp only [List.filter_cons,hn,ite_true,evalSPoly,h,mono_line]
      have ht : wt n+wc n<3 := of_decide_eq_true hn
      let P := (j:K)*evalMKey (units z) 10 0 n
      have hh : (wt n=0 ∧ wc n=0) ∨ (wt n=1 ∧ wc n=0) ∨ (wt n=0 ∧ wc n=1) ∨
          (wt n=2 ∧ wc n=0) ∨ (wt n=1 ∧ wc n=1) ∨ (wt n=0 ∧ wc n=2) := by omega
      unfold wt wc at hh
      rcases hh with h0|h1|h2|h3|h4|h5
      · exact ⟨a,c+P,e,by intro t;rw [h0.1,h0.2];unfold P;ring⟩
      · exact ⟨a+P,c,e,by intro t;rw [h1.1,h1.2];unfold P;ring⟩
      · exact ⟨a+P*k,c+P*b,e,by intro t;rw [h2.1,h2.2];unfold P;ring⟩
      · exact ⟨a,c,e+P,by intro t;rw [h3.1,h3.2];unfold P;ring⟩
      · exact ⟨a+P*b,c,e+P*k,by intro t;rw [h4.1,h4.2];unfold P;ring⟩
      · exact ⟨a+2*P*b*k,c+P*b^2,e+P*k^2,by intro t;rw [h5.1,h5.2];unfold P;ring⟩
    · exact ⟨a,c,e,by simpa only [List.filter_cons,hn,Bool.false_eq_true,ite_false] using h⟩

#print axioms mono_line
#print axioms peel
#print axioms low_linear
#print axioms low_quadratic
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut

/-! Read the three quadratic and three cubic terms directly from the
initial generators. The identities hold without inverting x or D and
for any intercept and slope of the variable c. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 24000
variable {K : Type} [Field K] [CharP K 31]

def Quad (P : K → K) (d : K) := ∃ a c : K, ∀ t : K, P t=c+a*t-d*t^2
def Cubic (P : K → K) (d : K) := ∃ a c e : K, ∀ t : K, P t=c+a*t+e*t^2+d*t^3

private theorem head5 : leader 2 (raw 5) = [(2147484672,30)] := by decide +kernel

theorem line5 (z : ℕ → K) (b k : K) :
    Quad (fun t => row (line z b k t) 5) (z 2) := by
  obtain ⟨a,c,h⟩ := low_linear z b k (raw 5)
  refine ⟨a,c,?_⟩
  intro t
  change evalSPoly 10 (line z b k t) (raw 5)=_
  rw [peel z b k t _ 2,h,head5]
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  norm_num [evalSPoly,evalMKey,line]
  linear_combination (z 2)*t^2*hp

private theorem head6 : leader 2 (raw 6) = [(2148532224,30)] := by decide +kernel

theorem line6 (z : ℕ → K) (b k : K) :
    Quad (fun t => row (line z b k t) 6) (z 4) := by
  obtain ⟨a,c,h⟩ := low_linear z b k (raw 6)
  refine ⟨a,c,?_⟩
  intro t
  change evalSPoly 10 (line z b k t) (raw 6)=_
  rw [peel z b k t _ 2,h,head6]
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  norm_num [evalSPoly,evalMKey,line]
  linear_combination (z 4)*t^2*hp

private theorem head7 : leader 2 (raw 7) = [(2147483648,24),(2147483649,27),(2147483680,29),(2147484672,23),(2147516416,20),(2148532224,23)] := by decide +kernel

theorem line7 (z : ℕ → K) (b k : K) :
    Quad (fun t => row (line z b k t) 7) (D z) := by
  obtain ⟨a,c,h⟩ := low_linear z b k (raw 7)
  refine ⟨a,c,?_⟩
  intro t
  change evalSPoly 10 (line z b k t) (raw 7)=_
  rw [peel z b k t _ 2,h,head7]
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  norm_num [evalSPoly,evalMKey,line,D]
  linear_combination (1+z 0+z 1+z 2+z 3+z 4)*t^2*hp

private theorem head8 : leader 3 (raw 8) = [(3221225472,23)] := by decide +kernel

theorem line8 (z : ℕ → K) (b k : K) :
    Cubic (fun t => row (line z b k t) 8) (-8) := by
  obtain ⟨a,c,e,h⟩ := low_quadratic z b k (raw 8)
  refine ⟨a,c,e,?_⟩
  intro t
  change evalSPoly 10 (line z b k t) (raw 8)=_
  rw [peel z b k t _ 3,h,head8]
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  norm_num [evalSPoly,evalMKey,line]
  linear_combination (1)*t^3*hp

private theorem head9 : leader 3 (raw 9) = [(3221225472,23)] := by decide +kernel

theorem line9 (z : ℕ → K) (b k : K) :
    Cubic (fun t => row (line z b k t) 9) (-8) := by
  obtain ⟨a,c,e,h⟩ := low_quadratic z b k (raw 9)
  refine ⟨a,c,e,?_⟩
  intro t
  change evalSPoly 10 (line z b k t) (raw 9)=_
  rw [peel z b k t _ 3,h,head9]
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  norm_num [evalSPoly,evalMKey,line]
  linear_combination (1)*t^3*hp

private theorem head10 : leader 3 (raw 10) = [(3221225472,9)] := by decide +kernel

omit [CharP K 31] in
theorem line10 (z : ℕ → K) (b k : K) :
    Cubic (fun t => row (line z b k t) 10) 9 := by
  obtain ⟨a,c,e,h⟩ := low_quadratic z b k (raw 10)
  refine ⟨a,c,e,?_⟩
  intro t
  change evalSPoly 10 (line z b k t) (raw 10)=_
  rw [peel z b k t _ 3,h,head10]
  norm_num [evalSPoly,evalMKey,line]

#print axioms line5
#print axioms line6
#print axioms line7
#print axioms line8
#print axioms line9
#print axioms line10
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut

/-! Eliminate the t parameter using one of the three nonzero quadratic
coefficients. A zero slope retains its constant restriction. When every
slope vanishes we test the discriminant over the given field. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {K : Type} [Field K]

def linearQ (P : K → K) (d : K) := P 1-P 0+d
def squareC (P : K → K) := 16*(P 1+P (-1)-2*P 0)
def linearC (P : K → K) (d : K) := P 1-P 0-squareC P-d

theorem quad_form {P : K → K} {d : K} (h : Quad P d) (t : K) :
    P t=P 0+linearQ P d*t-d*t^2 := by
  obtain ⟨a,c,hp⟩ := h
  unfold linearQ
  rw [hp t,hp 0,hp 1]
  ring

variable [CharP K 31]

theorem cubic_form {P : K → K} {d : K} (h : Cubic P d) (t : K) :
    P t=P 0+linearC P d*t+squareC P*t^2+d*t^3 := by
  obtain ⟨a,c,e,hp⟩ := h
  have hh : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  have he : squareC P=e := by
    unfold squareC
    rw [hp 1,hp (-1),hp 0]
    linear_combination e*hh
  unfold linearC
  rw [he,hp t,hp 1,hp 0]
  ring

def pairQ (d a c : K) (P : K → K) (D : K) : K × K :=
  (d*linearQ P D-D*a,d*P 0-D*c)

def pairC (d a c : K) (P : K → K) (w : K) : K × K :=
  (d^2*linearC P w+d*squareC P*a+w*(a^2+d*c),
    d^2*P 0+d*squareC P*c+w*a*c)

omit [CharP K 31] in
theorem reduceQ {d a c t D : K} (hd : d≠0) (h : d*t^2=a*t+c)
    {P : K → K} (hp : Quad P D) :
    P t=0 ↔ (pairQ d a c P D).1*t+(pairQ d a c P D).2=0 := by
  have he : (pairQ d a c P D).1*t+(pairQ d a c P D).2=d*P t := by
    rw [quad_form hp t]
    dsimp only [pairQ]
    linear_combination D*h
  rw [he,mul_eq_zero,or_iff_right hd]

theorem reduceC {d a c t w : K} (hd : d≠0) (h : d*t^2=a*t+c)
    {P : K → K} (hp : Cubic P w) :
    P t=0 ↔ (pairC d a c P w).1*t+(pairC d a c P w).2=0 := by
  have he : (pairC d a c P w).1*t+(pairC d a c P w).2=d^2*P t := by
    rw [cubic_form hp t]
    dsimp only [pairC]
    linear_combination -(d*squareC P+w*(d*t+a))*h
  rw [he,mul_eq_zero,or_iff_right (pow_ne_zero _ hd)]

def Test {ι : Type} (d a c : K) (v : ι → K × K) :=
  (∃ i, (v i).1≠0 ∧ d*(v i).2^2= -a*(v i).2*(v i).1+c*(v i).1^2 ∧
    ∀ j, (v j).1*(v i).2=(v j).2*(v i).1) ∨
  ((∀ i, v i=(0,0)) ∧ ∃ b : K, b^2=a^2+4*d*c)

theorem eliminate {ι : Type} (d a c : K) (hd : d≠0) (v : ι → K × K) :
    (∃ t : K, d*t^2=a*t+c ∧ ∀ i, (v i).1*t+(v i).2=0) ↔ Test d a c v := by
  constructor
  · rintro ⟨t,h,e⟩
    by_cases hn : ∃ i, (v i).1≠0
    · obtain ⟨i,hi⟩ := hn
      left
      refine ⟨i,hi,?_,?_⟩
      · have eq : (v i).2= -(v i).1*t := by linear_combination e i
        rw [eq]
        linear_combination (v i).1^2*h
      intro j
      linear_combination (v j).1*e i-(v i).1*e j
    right
    refine ⟨?_,2*d*t-a,?_⟩
    · intro i
      have hi : (v i).1=0 := Classical.byContradiction fun hi => hn ⟨i,hi⟩
      exact Prod.ext hi (by simpa [hi] using e i)
    linear_combination 4*d*h
  · rintro (⟨i,hi,h,e⟩|⟨h,b,hb⟩)
    · let t := -(v i).2/(v i).1
      have ht : (v i).1*t= -(v i).2 := by rw [mul_comm];exact (eq_div_iff hi).mp rfl
      refine ⟨t,?_,?_⟩
      · apply mul_left_cancel₀ (pow_ne_zero 2 hi)
        calc
          _ = d*((v i).1*t)^2 := by ring
          _ = -a*(v i).2*(v i).1+c*(v i).1^2 := by rw [ht,neg_sq,h]
          _ = _ := by linear_combination -a*(v i).1*ht
      intro j
      apply mul_left_cancel₀ hi
      linear_combination (v j).1*ht-e j
    have h2 : (2:K)≠0 := by
      intro h0
      have hh : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
      exact one_ne_zero (by linear_combination hh-15*h0 : (1:K)=0)
    let t := (a+b)/(2*d)
    have ht : 2*d*t=a+b := by rw [mul_comm]; exact (eq_div_iff (mul_ne_zero h2 hd)).mp rfl
    refine ⟨t,?_,?_⟩
    · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 h2) hd)
      linear_combination (2*d*t-a+b)*ht+hb
    intro i
    simp [h i]

def weightQ (z : ℕ → K) : Fin 3 → K := ![z 2,z 4,D z]
def weightC : Fin 3 → K := ![-8,-8,9]
def qLine (z : ℕ → K) (b k : K) (i : Fin 3) (t : K) := row (line z b k t) (5+i.val)
def cLine (z : ℕ → K) (b k : K) (i : Fin 3) (t : K) := row (line z b k t) (8+i.val)

theorem quad_rows (z : ℕ → K) (b k : K) (i : Fin 3) :
    Quad (qLine z b k i) (weightQ z i) := by
  fin_cases i
  · exact line5 z b k
  · exact line6 z b k
  · exact line7 z b k

theorem cubic_rows (z : ℕ → K) (b k : K) (i : Fin 3) :
    Cubic (cLine z b k i) (weightC i) := by
  fin_cases i
  · exact line8 z b k
  · exact line9 z b k
  · exact line10 z b k

def remainders (z : ℕ → K) (b k d a c : K) : Fin 3 ⊕ Fin 3 → K × K :=
  Sum.elim (fun i => pairQ d a c (qLine z b k i) (weightQ z i))
    (fun i => pairC d a c (cLine z b k i) (weightC i))

def checked (z : ℕ → K) (b k : K) (j : Fin 3) :=
  let d := weightQ z j
  let a := linearQ (qLine z b k j) d
  let c := qLine z b k j 0
  Test d a c (remainders z b k d a c)

theorem eliminated_rows (z : ℕ → K) (b k : K) (j : Fin 3) (hd : weightQ z j≠0) :
    (∃ t, (∀ i, qLine z b k i t=0) ∧ ∀ i, cLine z b k i t=0) ↔ checked z b k j := by
  let d := weightQ z j
  let a := linearQ (qLine z b k j) d
  let c := qLine z b k j 0
  change _ ↔ Test d a c (remainders z b k d a c)
  rw [←eliminate d a c hd]
  constructor
  · rintro ⟨t,hq,hc⟩
    have h : d*t^2=a*t+c := by
      have ht := hq j
      rw [quad_form (quad_rows z b k j) t] at ht
      unfold a c d
      linear_combination -ht
    refine ⟨t,h,?_⟩
    rintro (i|i)
    · exact (reduceQ hd h (quad_rows z b k i)).mp (hq i)
    · exact (reduceC hd h (cubic_rows z b k i)).mp (hc i)
  · rintro ⟨t,h,r⟩
    exact ⟨t,fun i => (reduceQ hd h (quad_rows z b k i)).mpr (r (.inl i)),
      fun i => (reduceC hd h (cubic_rows z b k i)).mpr (r (.inr i))⟩

#print axioms eliminate
#print axioms eliminated_rows
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut

/-! An exact reduction of the original eleven generators to a test with
no t variable. The slope 7 A works in characteristic 31 also on x=0.
The exceptional case of three zero quadratic coefficients is excluded by
the unit-ideal certificate for system 000. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
variable {K : Type} [Field K]

private theorem line_mono (z : ℕ → K) (b k t : K) :
    ∀ n i r, i+n≤5 → evalMKey (line z b k t) n i r=evalMKey z n i r
  | 0,_,_,_ => rfl
  | n+1,i,r,h => by
    change (line z b k t i)^(r%32)*evalMKey (line z b k t) n (i+1) (r/32) =
      z i^(r%32)*evalMKey z n (i+1) (r/32)
    have he : line z b k t i=z i := by
      unfold line
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    rw [he,line_mono z b k t n (i+1) (r/32) (by omega)]

private theorem line_sum (z : ℕ → K) (b k t : K) :
    ∀ p : Terms, evalSPoly 5 (line z b k t) p=evalSPoly 5 z p
  | [] => rfl
  | (m,c)::p => by
    change (c:K)*evalMKey (line z b k t) 5 0 m+evalSPoly 5 (line z b k t) p=
      (c:K)*evalMKey z 5 0 m+evalSPoly 5 z p
    rw [line_mono z b k t 5 0 m (by decide),line_sum z b k t p]

private theorem line_low (z : ℕ → K) (b k t : K) (i : ℕ) :
    low (line z b k t) i=low z i := line_sum z b k t _

theorem bottom_iff (z : ℕ → K) (b k t : K) :
    Bottom (line z b k t) ↔
    (∀ i, qLine z b k i t=0) ∧ ∀ i, cLine z b k i t=0 := by
  constructor
  · intro h
    exact ⟨fun i => h (5+i.val) (by omega) (by omega),
      fun i => h (8+i.val) (by omega) (by omega)⟩
  · rintro ⟨hq,hc⟩ i hi hj
    by_cases hl : i<8
    · have h := hq ⟨i-5,by omega⟩
      change row _ (5+(i-5))=0 at h
      rw [show 5+(i-5)=i by omega] at h
      exact h
    have h := hc ⟨i-8,by omega⟩
    change row _ (8+(i-8))=0 at h
    rw [show 8+(i-8)=i by omega] at h
    exact h

def slope (z : ℕ → K) := 7*A z
def intercept (z : ℕ → K) := z 9-slope z*z 6
def start (z : ℕ → K) := line z (intercept z) (slope z) 0

theorem start_six (z : ℕ → K) : start z 6=0 := rfl

theorem line_through (z : ℕ → K) :
    line (start z) (start z 9) (slope (start z)) (z 6)=z := by
  have hs : slope (start z)=slope z := rfl
  have hi : start z 9=intercept z := by
    change intercept z+slope z*0=_
    rw [mul_zero,add_zero]
  rw [hs,hi]
  funext i
  unfold start line
  split_ifs with h6 h9
  · rw [h6]
  · rw [h9,intercept,sub_add_cancel]
  · rfl

theorem same_weights (z : ℕ → K) : weightQ (start z)=weightQ z := rfl

variable [CharP K 31]

theorem high_translation (z : ℕ → K) (b t : K) :
    High (line z b (slope z) t) ↔
    E z=0 ∧ z 1*z 7=low z 1+z 2*z 5 ∧ z 1*z 8=low z 2+z 4*z 5 ∧
      D z*z 5= -B z ∧ 9*z 1*b=low z 4-4*z 1*z 7+2*z 7*z 8 := by
  rw [high_iff]
  unfold C B
  simp only [line_low]
  change (E z=0 ∧ z 1*z 7=low z 1+z 2*z 5 ∧ z 1*z 8=low z 2+z 4*z 5 ∧
    D z*z 5= -B z ∧ 9*z 1*(b+slope z*t)=low z 4+t*z 1*A z-4*z 1*z 7+2*z 7*z 8) ↔ _
  have hp : (31:K)=0 := by simpa using CharP.cast_eq_zero K 31
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  unfold slope
  constructor
  · intro h
    linear_combination h-2*z 1*A z*t*hp
  · intro h
    linear_combination h+2*z 1*A z*t*hp

theorem high_slice (z : ℕ → K) (hz : z 6=0) (t : K) :
    High (line z (z 9) (slope z) t) ↔ High z := by
  rw [high_translation,high_iff z]
  unfold C
  rw [hz,zero_mul,zero_mul,add_zero]

def Eliminated (z : ℕ → K) := z 6=0 ∧ High z ∧
  ∃ j : Fin 3, weightQ z j≠0 ∧ checked z (z 9) (slope z) j

theorem without_t [Algebra (ZMod 31) K] :
    (∃ z : ℕ → K, ∀ t ∈ orig, evalSPoly 10 z (unpackSPoly 2502 t)=0) ↔
    ∃ z : ℕ → K, Eliminated z := by
  constructor
  · rintro ⟨z,h⟩
    have hall (i : ℕ) (hi : i<11) : row z i=0 := by
      have hl : i<orig.length := hi
      unfold row raw
      rw [←List.getElem_eq_getD (h:=hl)]
      exact h _ (List.getElem_mem hl)
    have hx : ∃ j, weightQ z j≠0 := by
      rcases quadratic_pivot z hall with q|q|q
      · exact ⟨0,q⟩
      · exact ⟨1,q⟩
      · exact ⟨2,q⟩
    obtain ⟨j,hj⟩ := hx
    have hh : weightQ (start z) j≠0 := hj
    obtain ⟨hu,hb⟩ := (eleven_rows z).mp h
    refine ⟨start z,start_six z,?_,j,hh,?_⟩
    · rw [←high_slice _ (start_six z) (z 6),line_through]
      exact hu
    · apply (eliminated_rows _ _ _ _ hh).mp
      exact ⟨z 6,(bottom_iff _ _ _ _).mp (by rw [line_through];exact hb)⟩
  · rintro ⟨z,hz,hu,j,hj,ht⟩
    obtain ⟨t,hl⟩ := (eliminated_rows _ _ _ _ hj).mpr ht
    refine ⟨line z (z 9) (slope z) t,(eleven_rows _).mpr ?_⟩
    exact ⟨(high_slice z hz t).mpr hu,(bottom_iff _ _ _ _).mpr hl⟩

theorem reduced_ideal_iff :
    (1:Poly) ∈ ideal ↔ ∀ (F : Type) [Field F] [CharP F 31] [Algebra (ZMod 31) F],
      ¬∃ z : ℕ → F, Eliminated z := by
  rw [ideal_iff]
  constructor
  · intro h F _ _ _ he
    exact h F (solution_iff.mp (without_t.mpr he))
  · intro h F _ _ _ he
    exact h F (without_t.mp (solution_iff.mpr he))

#print axioms bottom_iff
#print axioms high_translation
#print axioms high_slice
#print axioms without_t
#print axioms reduced_ideal_iff
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut

/-! A denominator-free necessary test, retaining the square condition
for the converse over a fixed extension field. The solver can use the
pairwise determinants and single-line resultants in any order. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
variable {K : Type} [Field K] {ι : Type}

def minors (d a c : K) (v : ι → K × K) :=
  (∀ i j, (v i).1*(v j).2=(v i).2*(v j).1) ∧
  ∀ i, d*(v i).2^2= -a*(v i).2*(v i).1+c*(v i).1^2

variable [CharP K 31]
theorem minors_iff (d a c : K) (hd : d≠0) (v : ι → K × K) :
    Test d a c v ↔ minors d a c v ∧
      ((∀ i, (v i).1=0) → ∃ b : K, b^2=a^2+4*d*c) := by
  constructor
  · intro ok
    obtain ⟨t,h,e⟩ := (eliminate d a c hd v).mpr ok
    refine ⟨⟨?_,?_⟩,fun _ => ⟨2*d*t-a,?_⟩⟩
    · intro i j
      linear_combination (v i).1*e j-(v j).1*e i
    · intro i
      have he : (v i).2= -(v i).1*t := by linear_combination e i
      rw [he]
      linear_combination (v i).1^2*h
    linear_combination 4*d*h
  · rintro ⟨⟨m,q⟩,s⟩
    by_cases hn : ∃ i, (v i).1≠0
    · obtain ⟨i,hi⟩ := hn
      exact Or.inl ⟨i,hi,q i,fun j => m j i⟩
    have h0 : ∀ i, (v i).1=0 := fun i => Classical.byContradiction fun h => hn ⟨i,h⟩
    refine Or.inr ⟨?_,s h0⟩
    intro i
    have he := q i
    rw [h0 i,mul_zero,zero_pow (by decide : 2≠0),mul_zero,add_zero] at he
    refine Prod.ext (h0 i) ?_
    exact Classical.byContradiction fun h => mul_ne_zero hd (pow_ne_zero 2 h) he

theorem choose_pivot (z : ℕ → K) (j : Fin 3) (hj : weightQ z j≠0) :
    Eliminated z ↔ z 6=0 ∧ High z ∧ checked z (z 9) (slope z) j := by
  constructor
  · rintro ⟨ht,hh,i,hi,ha⟩
    refine ⟨ht,hh,(eliminated_rows _ _ _ j hj).mp ?_⟩
    exact (eliminated_rows _ _ _ i hi).mpr ha
  · rintro ⟨ht,hh,ha⟩
    exact ⟨ht,hh,j,hj,ha⟩

theorem main_chart (z : ℕ → K) (hx : z 1≠0) (hd : D z≠0) :
    Eliminated z ↔ z 6=0 ∧
      (E z=0 ∧ z 5=U z ∧ z 7=S z (U z) ∧ z 8=R z (U z) ∧ z 9=J z (U z)) ∧
      checked z (z 9) (slope z) 2 := by
  rw [choose_pivot z 2 (show weightQ z 2≠0 from hd),pivot_open z hx hd]

#print axioms minors_iff
#print axioms choose_pivot
#print axioms main_chart
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut
