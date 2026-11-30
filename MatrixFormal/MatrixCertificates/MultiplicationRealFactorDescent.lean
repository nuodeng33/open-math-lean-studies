import MatrixCertificates.MultiplicationSwapParity

/-! Exact real descent of the two equal-head factor rows in the normalized
square16 and product24 charts. The rank-one orbit matrix has an explicit
real lift precisely on its nonnegative-trace part. -/
namespace MultiplicationBudget.RealFactorDescent
open OddFiber SwapParity
open scoped BigOperators
noncomputable section

def outer {n : ℕ} {R : Type*} [Mul R] (d : Fin n → R) (i j : Fin n) := d i*d j

/-- Symmetry and the full rank-at-most-one identities at diagonal pivots. -/
def rankOne {n : ℕ} (Q : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, Q i j = Q j i) ∧ ∀ k i j, Q k k * Q i j = Q i k * Q j k

def tr {n : ℕ} (Q : Fin n → Fin n → ℝ) : ℝ := ∑ i, Q i i

/-- A signed choice of the half-difference on the open pivot Qkk>0. -/
def recover {n : ℕ} (k : Fin n) (Q : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun i => Q i k / Real.sqrt (Q k k)

theorem recover_spec {n : ℕ} (Q : Fin n → Fin n → ℝ) (h : rankOne Q)
    (k : Fin n) (hk : 0 < Q k k) : Q = outer (recover k Q) := by
  funext i j
  have hs := Real.sq_sqrt hk.le
  have hn := (Real.sqrt_pos.2 hk).ne'
  unfold outer recover
  field_simp
  nlinarith only [h.2 k i j,congrArg (fun y => y*Q i j) hs]

theorem recover_continuousAt {n : ℕ} (Q : Fin n → Fin n → ℝ) (k : Fin n)
    (hk : 0 < Q k k) : ContinuousAt (recover k) Q := by
  apply continuousAt_pi.2
  intro i
  unfold recover
  apply ContinuousAt.div
  · exact ((continuous_apply k : Continuous (fun f : Fin n → ℝ => f k)).comp (continuous_apply i)).continuousAt
  · exact (Real.continuous_sqrt.comp
      ((continuous_apply k : Continuous (fun f : Fin n → ℝ => f k)).comp (continuous_apply k))).continuousAt
  · exact (Real.sqrt_pos.2 hk).ne'

theorem real_outer_iff {n : ℕ} (Q : Fin n → Fin n → ℝ) :
    (∃ d, Q = outer d) ↔ rankOne Q ∧ 0 ≤ tr Q := by
  classical
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨⟨fun i j => mul_comm ..,fun k i j => by unfold outer; ring⟩,
      Finset.sum_nonneg fun i _ => mul_self_nonneg (d i)⟩
  · rintro ⟨⟨sym,minor⟩,trace⟩
    by_cases p : ∃ k, 0 < Q k k
    · obtain ⟨k,hk⟩ := p
      exact ⟨recover k Q,recover_spec Q ⟨sym,minor⟩ k hk⟩
    · push_neg at p
      have zero : ∑ i, Q i i = 0 := le_antisymm (Finset.sum_nonpos fun i _ => p i) trace
      have diag : ∀ i, Q i i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => p k)).mp zero i (Finset.mem_univ i)
      refine ⟨fun _ => 0,?_⟩
      funext i j
      have h := minor j i i
      rw [diag j,zero_mul] at h
      simpa [outer] using (mul_self_eq_zero.mp h.symm)

theorem negative_outer_iff {n : ℕ} (Q : Fin n → Fin n → ℝ) :
    (∃ d, Q = fun i j => -(outer d i j)) ↔ rankOne Q ∧ tr Q ≤ 0 := by
  have h := real_outer_iff (fun i j => -Q i j)
  constructor
  · rintro ⟨d,rfl⟩
    have a := (real_outer_iff (outer d)).mp ⟨d,rfl⟩
    refine ⟨⟨fun i j => congrArg Neg.neg (a.1.1 i j),fun k i j => by simpa using a.1.2 k i j⟩,?_⟩
    simpa [tr] using a.2
  · rintro ⟨u,t⟩
    have hh : rankOne (fun i j => -Q i j) := ⟨fun i j => congrArg Neg.neg (u.1 i j),
      fun k i j => by simpa using u.2 k i j⟩
    obtain ⟨d,e⟩ := h.mpr ⟨hh,by simpa [tr] using t⟩
    exact ⟨d,funext fun i => funext fun j => by simpa using congrArg Neg.neg (congrFun (congrFun e i) j)⟩

abbrev blockSize : Family → ℕ | .A => 5 | .C => 4
abbrev coreSize : Family → ℕ | .A => 23 | .C => 25

def raw {R : Type*} [Zero R] [One R] [Add R] (z : Fin 33 → R) (i : Fin 35) : R :=
  if i.val=0 then z 0 else if i.val=1 then 0 else if i.val=2 then z 1
  else if i.val=3 then z 3+1 else z ⟨i.val-2,by omega⟩

def prefixes {R : Type*} [CommRing R] (p : Fin 35 → R) (x : R) : Fin 5 → R :=
  let a := x*x
  let b := (a+p 0*x)*(a+p 1*x)
  let c := (b+p 2*x+p 3*a)*(b+p 4*x+p 5*a)
  let d := (b+p 6*x+p 7*a)*(c+p 8*x+p 9*a+p 10*b)
  ![x,a,b,c,d]

def lower {R : Type*} [CommRing R] (k : Family) (p : Fin 35 → R) (x : R) :
    Fin (blockSize k) → R := match k with
  | .A => prefixes p x
  | .C => fun j => prefixes p x j.castSucc

def multiplier {R : Type*} [CommRing R] (k : Family) (p : Fin 35 → R) (x : R) : R :=
  match k with
  | .A => p 34
  | .C => let b := prefixes p x
          p 33+p 34*(b 3+p 19*x+p 20*b 1+p 21*b 2)

def quad {n : ℕ} {R : Type*} [CommRing R] (Q : Fin n → Fin n → R) (a : Fin n → R) :=
  ∑ i, ∑ j, Q i j * a i * a j

private theorem quad_outer {n : ℕ} {R : Type*} [CommRing R] (d a : Fin n → R) :
    quad (outer d) a = (∑ i, d i*a i)^2 := by
  simp only [quad,outer,pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


def source {R : Type*} (k : Family) (b : Fin (coreSize k) → R)
    (u v : Fin (blockSize k) → R) (i : Fin 33) : R :=
  match k with
  | .A =>
    if h : i.val < 15 then b ⟨i.val, by change i.val < 23; omega⟩
    else if h : i.val < 20 then u ⟨i.val-15,by change i.val-15 < 5; omega⟩
    else if h : i.val < 25 then v ⟨i.val-20,by change i.val-20 < 5; omega⟩
    else b ⟨i.val-10,by change i.val-10 < 23; omega⟩
  | .C =>
    if h : i.val < 9 then b ⟨i.val, by change i.val < 25; omega⟩
    else if h : i.val < 13 then u ⟨i.val-9,by change i.val-9 < 4; omega⟩
    else if h : i.val < 17 then v ⟨i.val-13,by change i.val-13 < 4; omega⟩
    else b ⟨i.val-8,by change i.val-8 < 25; omega⟩

private theorem packed {R : Type*} (k : Family) (z : Fin 33 → R) :
    ∃ b u v, source k b u v = z := by
  cases k with
  | A =>
    refine ⟨![z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 7,z 8,z 9,z 10,z 11,z 12,z 13,z 14,z 25,z 26,z 27,z 28,z 29,z 30,z 31,z 32],![z 15,z 16,z 17,z 18,z 19],![z 20,z 21,z 22,z 23,z 24],?_⟩
    funext i; fin_cases i <;> rfl
  | C =>
    refine ⟨![z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 7,z 8,z 17,z 18,z 19,z 20,z 21,z 22,z 23,z 24,z 25,z 26,z 27,z 28,z 29,z 30,z 31,z 32],![z 9,z 10,z 11,z 12],![z 13,z 14,z 15,z 16],?_⟩
    funext i; fin_cases i <;> rfl

def centeredValue {R : Type*} [CommRing R] (k : Family) (b : Fin (coreSize k) → R)
    (m : Fin (blockSize k) → R) (Q : Fin (blockSize k) → Fin (blockSize k) → R) (x : R) : R :=
  let p := raw (source k b m m)
  Rank32.wire (shape k) p x - multiplier k p x * quad Q (lower k p x)

private theorem prod5 {R : Type*} [CommRing R] (head : R) (m d B : Fin 5 → R) :
    (head+(m 0+d 0)*B 0+(m 1+d 1)*B 1+(m 2+d 2)*B 2+(m 3+d 3)*B 3+(m 4+d 4)*B 4)*(head+(m 0-d 0)*B 0+(m 1-d 1)*B 1+(m 2-d 2)*B 2+(m 3-d 3)*B 3+(m 4-d 4)*B 4) =
      (head+m 0*B 0+m 1*B 1+m 2*B 2+m 3*B 3+m 4*B 4)*(head+m 0*B 0+m 1*B 1+m 2*B 2+m 3*B 3+m 4*B 4) - (∑ i, d i*B i)^2 := by
  have e : (∑ i, d i*B i) = d 0*B 0+(d 1*B 1+(d 2*B 2+(d 3*B 3+(d 4*B 4)))) := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]; rfl
  rw [e]
  ring

private theorem prod4 {R : Type*} [CommRing R] (head : R) (m d B : Fin 4 → R) :
    (head+(m 0+d 0)*B 0+(m 1+d 1)*B 1+(m 2+d 2)*B 2+(m 3+d 3)*B 3)*(head+(m 0-d 0)*B 0+(m 1-d 1)*B 1+(m 2-d 2)*B 2+(m 3-d 3)*B 3) =
      (head+m 0*B 0+m 1*B 1+m 2*B 2+m 3*B 3)*(head+m 0*B 0+m 1*B 1+m 2*B 2+m 3*B 3) - (∑ i, d i*B i)^2 := by
  have e : (∑ i, d i*B i) = d 0*B 0+(d 1*B 1+(d 2*B 2+(d 3*B 3))) := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]; rfl
  rw [e]
  ring

set_option maxHeartbeats 3000000 in
theorem wire_diff {R : Type*} [CommRing R] (k : Family) (b : Fin (coreSize k) → R)
    (m d : Fin (blockSize k) → R) (x : R) :
    Rank32.wire (shape k) (raw (source k b (m+d) (m-d))) x =
      centeredValue k b m (outer d) x := by
  simp only [centeredValue,quad_outer]
  cases k with
  | A =>
    let p := raw (source .A b m m)
    let B := prefixes p x
    let head := (B 2+p 11*x+p 12*B 1)*(B 4+p 13*x+p 14*B 1+p 15*B 2+p 16*B 3)
    let r := p 27+p 28*x+p 29*B 1+p 30*B 2+p 31*B 3+p 32*B 4+p 33*head
    change r+p 34*((head+(m 0+d 0)*B 0+(m 1+d 1)*B 1+(m 2+d 2)*B 2+(m 3+d 3)*B 3+(m 4+d 4)*B 4)*(head+(m 0-d 0)*B 0+(m 1-d 1)*B 1+(m 2-d 2)*B 2+(m 3-d 3)*B 3+(m 4-d 4)*B 4)) =
      r+p 34*((head+m 0*B 0+m 1*B 1+m 2*B 2+m 3*B 3+m 4*B 4)*(head+m 0*B 0+m 1*B 1+m 2*B 2+m 3*B 3+m 4*B 4))-p 34*(∑ i, d i*B i)^2
    rw [prod5,mul_sub]; abel
  | C =>
    let p := raw (source .C b m m)
    let u := prefixes p x
    let B : Fin 4 → R := fun i => u i.castSucc
    let head := u 4
    let r := p 27+p 28*x+p 29*u 1+p 30*u 2+p 31*u 3+p 32*u 4
    let f := u 3+p 19*x+p 20*u 1+p 21*u 2
    let tail := fun e => e+p 22*x+p 23*u 1+p 24*u 2+p 25*u 3+p 26*u 4
    change r+p 33*((head+(m 0+d 0)*B 0+(m 1+d 1)*B 1+(m 2+d 2)*B 2+(m 3+d 3)*B 3)*(head+(m 0-d 0)*B 0+(m 1-d 1)*B 1+(m 2-d 2)*B 2+(m 3-d 3)*B 3))+p 34*(f*tail ((head+(m 0+d 0)*B 0+(m 1+d 1)*B 1+(m 2+d 2)*B 2+(m 3+d 3)*B 3)*(head+(m 0-d 0)*B 0+(m 1-d 1)*B 1+(m 2-d 2)*B 2+(m 3-d 3)*B 3))) =
      r+p 33*((head+m 0*B 0+m 1*B 1+m 2*B 2+m 3*B 3)*(head+m 0*B 0+m 1*B 1+m 2*B 2+m 3*B 3))+p 34*(f*tail ((head+m 0*B 0+m 1*B 1+m 2*B 2+m 3*B 3)*(head+m 0*B 0+m 1*B 1+m 2*B 2+m 3*B 3)))-(p 33+p 34*f)*(∑ i, d i*B i)^2
    rw [prod4]
    have td (a v : R) : tail (a-v) = tail a-v := by dsimp only [tail]; abel
    rw [td]
    simp only [mul_sub,add_mul]
    abel_nf; ring

private theorem raw_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : Fin 33 → R) : f ∘ raw z = raw (f ∘ z) := by
  funext i
  simp only [Function.comp_apply,raw]
  split_ifs <;> simp

private theorem source_map {R S : Type*} (f : R → S) (k : Family)
    (b : Fin (coreSize k) → R) (u v : Fin (blockSize k) → R) :
    f ∘ source k b u v = source k (f ∘ b) (f ∘ u) (f ∘ v) := by
  cases k <;> funext i <;> fin_cases i <;> rfl

def orbitPoly (k : Family) (b : Fin (coreSize k) → ℝ) (m : Fin (blockSize k) → ℝ)
    (Q : Fin (blockSize k) → Fin (blockSize k) → ℝ) : Polynomial ℝ :=
  centeredValue k (Polynomial.C ∘ b) (Polynomial.C ∘ m) (fun i j => Polynomial.C (Q i j)) Polynomial.X

private theorem base_rows (k : Family) (z : Fin 33 → ℝ) :
    ∀ i : Fin 33, MvPolynomial.eval z (wireRows (shape k) normalizedWeights i) =
      (Rank32.wire (shape k) (Polynomial.C ∘ raw z) Polynomial.X).coeff i := by
  let e := MvPolynomial.eval z
  let φ := Polynomial.mapRingHom e
  have norm (j : Fin 35) : e (normalizedWeights j) = raw z j := by
    unfold normalizedWeights raw; split_ifs <;> simp [e]
  have eq := Rank32.wire_map (shape k) φ φ.map_add φ.map_mul
    (fun j => Polynomial.C (normalizedWeights j)) Polynomial.X
  have par : φ ∘ (fun j => Polynomial.C (normalizedWeights j)) = Polynomial.C ∘ raw z := by
    funext j; simp [φ,norm,Function.comp_apply]
  rw [par,show φ Polynomial.X=Polynomial.X by simp [φ]] at eq
  intro i
  exact (Polynomial.coeff_map (p:=Rank32.wire _ _ Polynomial.X) (f:=e) i).symm.trans
    (congrArg (fun p=>p.coeff i) eq)

private theorem descended_rows (k : Family) (b : Fin (coreSize k) → ℝ)
    (m d : Fin (blockSize k) → ℝ) (i : Fin 33) :
    MvPolynomial.eval (source k b (m+d) (m-d)) (wireRows (shape k) normalizedWeights i) =
      (orbitPoly k b m (outer d)).coeff i := by
  rw [base_rows,raw_map,source_map]
  have add : (Polynomial.C : ℝ →+* Polynomial ℝ) ∘ (m+d) = (Polynomial.C ∘ m)+(Polynomial.C ∘ d) := by
    funext j; exact map_add Polynomial.C _ _
  have sub : (Polynomial.C : ℝ →+* Polynomial ℝ) ∘ (m-d) = (Polynomial.C ∘ m)-(Polynomial.C ∘ d) := by
    funext j; exact map_sub Polynomial.C _ _
  rw [add,sub,wire_diff]
  unfold orbitPoly
  have o : (fun i j => Polynomial.C (outer d i j)) = outer (Polynomial.C ∘ d) := by
    funext i j; exact map_mul Polynomial.C _ _
  rw [o]

/-- Exact real membership in each actual normalized coefficient chart after
replacing the unordered pair of rows by its midpoint and real orbit matrix. -/
theorem normalized_real_fiber_iff (k : Family) (v : Fin 33 → ℝ) :
    (∃ z : Fin 33 → ℝ, ∀ i, MvPolynomial.eval z (wireRows (shape k) normalizedWeights i) = v i) ↔
      ∃ b m Q, rankOne Q ∧ 0 ≤ tr Q ∧ ∀ i : Fin 33, (orbitPoly k b m Q).coeff i = v i := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨b,u,w,rfl⟩ := packed k z
    let m := fun i => (u i+w i)/2
    let d := fun i => (u i-w i)/2
    have plus : m+d=u := by funext i; simp only [Pi.add_apply,m,d]; ring
    have minus : m-d=w := by funext i; simp only [Pi.sub_apply,m,d]; ring
    have gram := (real_outer_iff (outer d)).mp ⟨d,rfl⟩
    refine ⟨b,m,outer d,gram.1,gram.2,fun i=>?_⟩
    rw [← descended_rows,plus,minus]; exact hz i
  · rintro ⟨b,m,Q,rank,trace,eq⟩
    obtain ⟨d,rfl⟩ := (real_outer_iff Q).mpr ⟨rank,trace⟩
    exact ⟨source k b (m+d) (m-d),fun i => (descended_rows k b m d i).trans (eq i)⟩

/-- Negative trace gives a purely imaginary half-difference in the complex
fibre of the orbit invariants and prevents a real lift of that same orbit. -/
theorem conjugate_only {n : ℕ} (Q : Fin n → Fin n → ℝ) (rank : rankOne Q) (neg : tr Q < 0) :
    (¬ ∃ d : Fin n → ℝ, Q = outer d) ∧
      ∃ t : Fin n → ℝ, t≠0 ∧ ∀ i j, (Q i j : ℂ) = (Complex.I * (t i : ℂ)) * (Complex.I * (t j : ℂ)) := by
  refine ⟨fun real => (not_le_of_gt neg) ((real_outer_iff Q).mp real).2,?_⟩
  obtain ⟨t,h⟩ := (negative_outer_iff Q).mpr ⟨rank,neg.le⟩
  refine ⟨t,?_,fun i j=>?_⟩
  · rintro rfl; simp [h,tr,outer] at neg
  · rw [h]; simp only [outer,Complex.ofReal_neg,Complex.ofReal_mul]
    linear_combination -(t i:ℂ)*(t j:ℂ)*Complex.I_sq

/-- The negative-trace part has actual conjugate factor rows m+It and m-It
in the complex wire. Their fixed real invariant data have no real lift. -/
theorem negative_complex_wire (k : Family) (b : Fin (coreSize k) → ℝ)
    (m : Fin (blockSize k) → ℝ) (Q : Fin (blockSize k) → Fin (blockSize k) → ℝ)
    (rank : rankOne Q) (neg : tr Q < 0) :
    ∃ t : Fin (blockSize k) → ℝ, t ≠ 0 ∧ ∀ x : ℂ,
      Rank32.wire (shape k) (raw (source k (fun j => (b j : ℂ))
        (fun j => (m j : ℂ) + Complex.I * (t j : ℂ))
        (fun j => (m j : ℂ) - Complex.I * (t j : ℂ)))) x =
        centeredValue k (fun j => (b j : ℂ)) (fun j => (m j : ℂ)) (fun i j => (Q i j : ℂ)) x := by
  obtain ⟨t,ne,eq⟩ := (conjugate_only Q rank neg).2
  have matrix : (fun i j => (Q i j : ℂ)) = outer (fun j => Complex.I*(t j : ℂ)) :=
    funext fun i => funext fun j => eq i j
  refine ⟨t,ne,fun x=>?_⟩
  rw [matrix]
  exact wire_diff k (fun j => (b j : ℂ)) (fun j => (m j : ℂ)) (fun j=>Complex.I*(t j : ℂ)) x

theorem only_two_differences {n : ℕ} (u v : Fin n → ℝ) (eq : outer u = outer v) :
    u=v ∨ u = -v := by
  by_cases ex : ∃ k, v k ≠ 0
  · obtain ⟨k,hk⟩ := ex
    have diag : u k ^ 2 = v k ^ 2 := by
      simpa only [pow_two,outer] using congrFun (congrFun eq k) k
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp diag with h | h
    · left; funext i
      apply mul_right_cancel₀ hk
      simpa only [outer,h] using congrFun (congrFun eq i) k
    · right; funext i
      apply mul_right_cancel₀ hk
      have pair : u i * u k = v i * v k := congrFun (congrFun eq i) k
      rw [h] at pair
      change u i * v k = -(v i) * v k
      linear_combination -pair
  · push_neg at ex
    left; funext i
    have zero : u i * u i = 0 := by simpa [outer,ex] using congrFun (congrFun eq i) i
    rw [ex i]; exact mul_self_eq_zero.mp zero

#print axioms wire_diff
#print axioms real_outer_iff
#print axioms recover_continuousAt
#print axioms normalized_real_fiber_iff
#print axioms conjugate_only
#print axioms negative_complex_wire
#print axioms only_two_differences
end
end MultiplicationBudget.RealFactorDescent
