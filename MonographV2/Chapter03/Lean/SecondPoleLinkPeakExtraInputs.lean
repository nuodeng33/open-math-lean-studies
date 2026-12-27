import SecondPoleLinkPeakExtraWeight
import SecondPoleLinkPeakExtraRelations
import SecondPoleLinkPeakExtraMeasure

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- The scale of a coefficient depends on its distance to the leading
coefficient. Odd coefficients start at distance three. -/
def width (F C : Γ) (n : ℕ) : Γ :=
  if n%2=0 then F^(n/2) else C*F^((n-3)/2)

theorem width_mul (F C : Γ) {m n : ℕ}
    (h : m≠1 ∧ n≠1 ∧ (m%2=0 ∨ n%2=0)) :
    width F C (m+n)=width F C m*width F C n := by
  unfold width
  by_cases e : m%2=0
  · by_cases a : n%2=0
    · rw [ite_eq_left e,ite_eq_left a,ite_eq_left (by omega : (m+n)%2=0),
        ←pow_add,show m/2+n/2=(m+n)/2 by omega]
    rw [ite_eq_left e,ite_eq_right a,ite_eq_right (by omega : (m+n)%2≠0),mul_left_comm,
      ←pow_add,show m/2+(n-3)/2=(m+n-3)/2 by omega]
  have a : n%2=0 := h.2.2.resolve_left e
  rw [ite_eq_right e,ite_eq_left a,ite_eq_right (by omega : (m+n)%2≠0),mul_assoc,
    ←pow_add,show (m-3)/2+n/2=(m+n-3)/2 by omega]

structure Trace (v : Valuation K Γ) (F C : Γ) (n : ℕ) (x a : K) : Prop where
  bound : v x^3≤width F C n
  error : v (x-a)^3<width F C n

namespace Trace
variable {v : Valuation K Γ} {F C : Γ} {m n : ℕ} {x y a b : K}

theorem real (h : v x^3<width F C n) : Trace v F C n x 0 :=
  ⟨h.le,by rwa [sub_zero]⟩

theorem exactVal (pos : 0<width F C n) (h : v x^3≤width F C n) : Trace v F C n x x :=
  ⟨h,by rw [sub_self,map_zero,zero_pow (by decide : (3:ℕ)≠0)];exact pos⟩

theorem sum (v : Valuation K Γ) (x y : K) :
    v (x+y)^3≤max (v x^3) (v y^3) := by
  rcases le_total (v x) (v y) with h|h
  · exact (pow_le_pow_left₀ zero_le (v.map_add_le h le_rfl) _).trans (le_max_right _ _)
  exact (pow_le_pow_left₀ zero_le (v.map_add_le le_rfl h) _).trans (le_max_left _ _)

theorem model (h : Trace v F C n x a) : v a^3≤width F C n := by
  have t := sum v x (-(x-a))
  rw [←sub_eq_add_neg,sub_sub_cancel,v.map_neg] at t
  exact t.trans (max_le h.bound h.error.le)

theorem add (h : Trace v F C n x a) (k : Trace v F C n y b) :
    Trace v F C n (x+y) (a+b) := by
  refine ⟨(sum v x y).trans (max_le h.bound k.bound),?_⟩
  rw [show x+y-(a+b)=(x-a)+(y-b) by ring]
  exact (sum v _ _).trans_lt (max_lt h.error k.error)

theorem neg (h : Trace v F C n x a) : Trace v F C n (-x) (-a) := by
  constructor
  · rw [v.map_neg];exact h.bound
  rw [show -x- -a= -(x-a) by ring,v.map_neg]
  exact h.error

theorem sub (h : Trace v F C n x a) (k : Trace v F C n y b) :
    Trace v F C n (x-y) (a-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Trace v F C m x a) (k : Trace v F C n y b)
    (p : m≠1 ∧ n≠1 ∧ (m%2=0 ∨ n%2=0)) : Trace v F C (m+n) (x*y) (a*b) := by
  have hm := lt_of_le_of_lt zero_le h.error
  have hn := lt_of_le_of_lt zero_le k.error
  constructor
  · rw [map_mul,mul_pow,width_mul F C p]
    exact mul_le_mul h.bound k.bound zero_le zero_le
  rw [show x*y-a*b=(x-a)*y+a*(y-b) by ring,width_mul F C p]
  apply (sum v _ _).trans_lt
  rw [map_mul,map_mul,mul_pow,mul_pow]
  apply max_lt
  · exact (mul_le_mul_of_nonneg_left k.bound zero_le).trans_lt
      (mul_lt_mul_of_pos_right h.error hn)
  exact (mul_le_mul_of_nonneg_right h.model zero_le).trans_lt
    (mul_lt_mul_of_pos_left k.error hm)

theorem mul_const (h : Trace v F C n x a) (z : K) (e : v z=1) :
    Trace v F C n (z*x) (z*a) := by
  constructor
  · rw [map_mul,e,one_mul];exact h.bound
  rw [←mul_sub,map_mul,e,one_mul];exact h.error

theorem div_const (h : Trace v F C n x a) (z : K) (e : v z=1) :
    Trace v F C n (x/z) (a/z) := by
  constructor
  · rw [map_div₀,e,div_one];exact h.bound
  rw [←sub_div,map_div₀,e,div_one];exact h.error

theorem transport (h : Trace v F C n x a) {x' a' : K} (e : x'=x) (f : a'=a) :
    Trace v F C n x' a' := by rwa [e,f]

#print axioms real
#print axioms exactVal
#print axioms sum
#print axioms model
#print axioms add
#print axioms neg
#print axioms sub
#print axioms mul
#print axioms mul_const
#print axioms div_const
#print axioms transport
end Trace
#print axioms width
#print axioms width_mul
#print axioms Trace
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
def cost (M B F : Γ) := max 1 (B^3/(M^6*F^4))

structure Rate (M A B F : Γ) : Prop where
  pos : 0<M
  high : 1<F
  small : M^3*F^2<1
  first : A^3<F
  mid : M*F≤A
  last : M*A^2≤B

namespace Rate
variable {M A B F : Γ} (h : Rate M A B F)
include h

theorem fpos : 0<F := zero_lt_one.trans h.high
theorem apos : 0<A := (mul_pos h.pos h.fpos).trans_le h.mid
theorem bpos : 0<B := (mul_pos h.pos (pow_pos h.apos 2)).trans_le h.last
omit h in
theorem cost_one : 1≤cost M B F := le_max_left _ _
theorem cost_pos : 0<cost M B F :=
  (div_pos (pow_pos h.bpos 3) (mul_pos (pow_pos h.pos 6) (pow_pos h.fpos 4))).trans_le (le_max_right _ _)

theorem small_sq : M^6*F^4<1 := by
  rw [show M^6*F^4=(M^3*F^2)^2 by simp only [pow_succ,pow_zero];ac_rfl]
  exact pow_lt_one₀ zero_le h.small (by decide)

theorem cost_size : B^3≤cost M B F*(M^6*F^4) :=
  (div_le_iff₀ (mul_pos (pow_pos h.pos 6) (pow_pos h.fpos 4))).mp (le_max_right _ _)

theorem odd_small : B^3<cost M B F :=
  h.cost_size.trans_lt (mul_lt_of_lt_one_right h.cost_pos h.small_sq)

theorem g_small {G : Γ} (hg : M*G≤B) : G^3<cost M B F*F^2 := by
  apply (mul_lt_mul_iff_right₀ (pow_pos h.pos 3)).mp
  rw [←mul_pow]
  refine (pow_le_pow_left₀ zero_le hg _).trans_lt (h.cost_size.trans_lt ?_)
  rw [show cost M B F*(M^6*F^4)=M^3*(cost M B F*F^2)*(M^3*F^2) by simp only [pow_succ,pow_zero];ac_rfl]
  exact mul_lt_of_lt_one_right (mul_pos (pow_pos h.pos _) (mul_pos h.cost_pos (pow_pos h.fpos _))) h.small

theorem e_small {E : Γ} (he : M*E≤A*B) : E^3<cost M B F*F^3 := by
  apply (mul_lt_mul_iff_right₀ (pow_pos h.pos 3)).mp
  rw [←mul_pow]
  refine (pow_le_pow_left₀ zero_le he _).trans_lt ?_
  rw [mul_pow]
  refine (mul_le_mul h.first.le h.cost_size zero_le zero_le).trans_lt ?_
  rw [show F*(cost M B F*(M^6*F^4))=M^3*(cost M B F*F^3)*(M^3*F^2) by simp only [pow_succ,pow_zero];ac_rfl]
  exact mul_lt_of_lt_one_right (mul_pos (pow_pos h.pos _) (mul_pos h.cost_pos (pow_pos h.fpos _))) h.small

theorem principal : M^12*(cost M B F*F^9)≤(A*B)^3 := by
  rw [cost]
  rcases max_choice (1:Γ) (B^3/(M^6*F^4)) with e|e
  · rw [e,one_mul]
    have r : M^3*F^2≤B := by
      rw [show M^3*F^2=M*(M*F)^2 by simp only [pow_succ,pow_zero];ac_rfl]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.mid _) zero_le).trans h.last
    rw [show M^12*F^9=(M*F*(M^3*F^2))^3 by simp only [pow_succ,pow_zero];ac_rfl]
    exact pow_le_pow_left₀ zero_le (mul_le_mul h.mid r zero_le zero_le) _
  rw [e]
  rw [show M^12*(B^3/(M^6*F^4)*F^9)=(M*F*B)^3*(M^3*F^2) by
    rw [div_mul_eq_mul_div,←mul_div_assoc,div_eq_iff (mul_pos (pow_pos h.pos 6) (pow_pos h.fpos 4)).ne']
    simp only [pow_succ,pow_zero]
    ac_rfl]
  exact (mul_le_of_le_one_right zero_le h.small.le).trans
    (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_right h.mid zero_le) _)

theorem even_minor : M^15*F^11<A^3 := by
  rw [show M^15*F^11=(M*F)^3*(M^3*F^2)^4 by simp only [pow_succ,pow_zero];ac_rfl]
  exact (mul_lt_of_lt_one_right (pow_pos (mul_pos h.pos h.fpos) _)
    (pow_lt_one₀ zero_le h.small (by decide))).trans_le (pow_le_pow_left₀ zero_le h.mid _)

theorem odd_minor : M^15*(cost M B F*F^10)<B^3 := by
  rw [show M^15*(cost M B F*F^10)=M^12*(cost M B F*F^9)*(M^3*F) by simp only [pow_succ,pow_zero];ac_rfl]
  refine (mul_le_mul_of_nonneg_right h.principal zero_le).trans_lt ?_
  rw [mul_pow,show A^3*B^3*(M^3*F)=B^3*(M^3*(A^3*F)) by simp only [pow_succ,pow_zero];ac_rfl]
  apply mul_lt_of_lt_one_right (pow_pos h.bpos _)
  have e := mul_le_mul_of_nonneg_right h.first.le (zero_le : 0≤F)
  rw [←sq] at e
  exact (mul_le_mul_of_nonneg_left e zero_le).trans_lt h.small

theorem odd_next : M^15*(cost M B F*F^11)<(A*B)^3 := by
  rw [show M^15*(cost M B F*F^11)=M^12*(cost M B F*F^9)*(M^3*F^2) by simp only [pow_succ,pow_zero];ac_rfl]
  exact (mul_le_mul_of_nonneg_right h.principal zero_le).trans_lt
    (mul_lt_of_lt_one_right (pow_pos (mul_pos h.apos h.bpos) _) h.small)

theorem step {D N : Γ} (e : M^15*D<N) : M^18*(D*F^2)<N := by
  rw [show M^18*(D*F^2)=M^15*D*(M^3*F^2) by simp only [pow_succ,pow_zero];ac_rfl]
  exact (mul_le_of_le_one_right zero_le h.small.le).trans_lt e

#print axioms fpos
#print axioms apos
#print axioms bpos
#print axioms cost_one
#print axioms cost_pos
#print axioms small_sq
#print axioms cost_size
#print axioms odd_small
#print axioms g_small
#print axioms e_small
#print axioms principal
#print axioms even_minor
#print axioms odd_minor
#print axioms odd_next
#print axioms step
end Rate
#print axioms cost
#print axioms Rate
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

/-- Original input for the computation in descending powers, with
the odd residual direction normalized before any cancellations. -/
structure Inputs (v : Valuation K Γ) (F C : Γ) (x : Upper.Raw K)
    (Y T V W P L : ℕ→K) : Prop where
  source : Upper.Source x Y T V W P L
  pos : 0<F
  live : 0<C
  two : v 2=1
  three : v 3=1
  y : ∀ j, j≤30 → Trace v F C (32-j) (Y j) (if j=29 then x.y 29 else 0)
  t2 : Trace v F C 2 (T 10) 0
  t3 : Trace v F C 3 (T 9) (3/8*x.y 29)
  t4 : Trace v F C 4 (T 8) x.d
  l6 : Trace v F C 6 (L 6) x.f
  l7 : Trace v F C 7 (L 5) 0
  p9 : Trace v F C 9 (P 11) 0

variable {v : Valuation K Γ} {F C : Γ} {x : Upper.Raw K} {Y T V W P L : ℕ→K}
theorem Inputs.positive (a : Inputs v F C x Y T V W P L) (n : ℕ) :
    0<width F C n := by
  unfold width
  split
  · exact pow_pos a.pos _
  exact mul_pos a.live (pow_pos a.pos _)

theorem Inputs.p10 (a : Inputs v F C x Y T V W P L) :
    Trace v F C 10 (P 10) 0 := by
  rw [a.source.p10]
  exact Trace.real (by rw [map_zero,zero_pow (by decide : (3:ℕ)≠0)];exact a.positive 10)

theorem width_le {n : ℕ} (f : 1<F) (c : 1≤C) (lo : 2≤n) (ne : n≠3) :
    1<width F C n := by
  unfold width
  split
  · exact one_lt_pow₀ f (by omega)
  exact lt_of_lt_of_le (one_lt_pow₀ f (show (n-3)/2≠0 by omega))
    (le_mul_of_one_le_left zero_le c)

theorem build_inputs {μ : K} {A B : Γ}
    (d : Rate (v μ) A B F) (h : Upper.Bounds v μ A B x) (k : Upper.Source x Y T V W P L)
    (hy : ∀ j, j≤30 → v (Y j)≤1) (ht : v (T 10)^3<F)
    (hd : v x.d^3≤F^2) (hf : v x.f=F) :
    Inputs v F (cost (v μ) B F) x Y T V W P L := by
  let D := cost (v μ) B F
  have a : v 2=1 := by simpa only [Nat.cast_ofNat] using h.scalar 2 (by decide)
  have b : v 3=1 := by simpa only [Nat.cast_ofNat] using h.scalar 3 (by decide)
  have c : v 8=1 := by simpa only [Nat.cast_ofNat] using h.scalar 8 (by decide)
  have live : 0<D := d.cost_pos
  have step : 1≤D := Rate.cost_one
  have m : v (x.y 29)^3≤D := (pow_le_one₀ zero_le (h.label 29)).trans step
  have first : width F D 2=F := by simp [width]
  have second : width F D 3=D := by simp [width]
  have tg : v x.g^3<D*F^2 := d.g_small (by rw [←map_mul];exact h.g)
  have te : v x.e^3<D*F^3 := d.e_small (by rw [←map_mul];exact h.e)
  refine ⟨k,d.fpos,live,a,b,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    by_cases e : j=29
    · subst j
      rw [ite_eq_left rfl,k.tag3]
      refine Trace.exactVal ?_ ?_
      · change 0<width F D 3
        rwa [second]
      change v (x.y 29)^3≤width F D 3
      rwa [second]
    rw [ite_eq_right e]
    exact Trace.real ((pow_le_one₀ zero_le (hy j hj)).trans_lt
      (width_le d.high step (by omega) (by omega)))
  · apply Trace.real
    rwa [first]
  · have t : Trace v F D 3 x.b 0 :=
      Trace.real ((pow_le_pow_left₀ zero_le h.b 3).trans_lt (d.odd_small.trans_eq second.symm))
    have j : Trace v F D 3 (3/8*x.y 29) (3/8*x.y 29) := by
      apply Trace.exactVal
      · rwa [second]
      rw [second,map_mul,map_div₀,b,c,div_one,one_mul]
      exact m
    rw [k.raw3]
    simpa only [add_zero] using j.add t
  · rw [k.raw4]
    change Trace v F D 4 x.d x.d
    apply Trace.exactVal
    · exact pow_pos d.fpos 2
    exact hd
  · rw [k.l6]
    apply Trace.exactVal
    · exact pow_pos d.fpos 3
    rw [hf]
    exact le_rfl
  · rw [k.l7]
    exact Trace.real tg
  rw [k.p9]
  exact Trace.real te

#print axioms Inputs
#print axioms Inputs.positive
#print axioms Inputs.p10
#print axioms width_le
#print axioms build_inputs
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Front
