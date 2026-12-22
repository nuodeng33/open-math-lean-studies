module

public import Generic32.RowChanges

@[expose] public section

namespace MultiplicationBudget.Degree32BLinear
open Polynomial MultiplicationBudget.Normal
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
noncomputable section

/-! ### Recovery of the six upper rows -/

theorem upper_heads (x : BPoint) (p : ℝ[X]) :
    (x.rem p).coeff 30=p.coeff 30-(3*x.u+2*x.s) ∧
    (x.rem p).coeff 29=p.coeff 29-(3*x.v+2*x.t) ∧
    (x.rem p).coeff 27=p.coeff 27-(3*x.w+4*(x.u*(x.v+x.t)+x.v*(x.u+x.s))-4*x.u*x.v+2*(x.u+x.s)*(x.v+x.t)) := by
  obtain ⟨ch,dh⟩ := x.topPair
  obtain ⟨c8,c7,c6,c5⟩ := x.ctable
  obtain ⟨d12,d11,d10,d9⟩ := x.dtable
  have d7 : x.d.coeff 7=x.w+x.u*x.t+x.v*x.s := by simp only [BPoint.d,twelve,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have c3 : x.c.coeff 3=x.w := by simp only [BPoint.c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have cz (i : ℕ) (hi : 8 < i) : x.c.coeff i=0 := coeff_eq_zero_of_natDegree_lt (ch.deg.trans_lt hi)
  have dz (i : ℕ) (hi : 12 < i) : x.d.coeff i=0 := coeff_eq_zero_of_natDegree_lt (dh.deg.trans_lt hi)
  have d2z (i : ℕ) (hi : 24 < i) : (x.d^2).coeff i=0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow,dh.deg]; omega)
  have values : (x.d^2).coeff 24=1 ∧ (x.d^2).coeff 23=0 ∧ (x.d^2).coeff 22=2*(x.u+x.s) ∧
      (x.d^2).coeff 21=2*(x.v+x.t) ∧ (x.d^2).coeff 19=2*(x.w+x.u*x.t+x.v*x.s)+2*(x.u+x.s)*(x.v+x.t) := by
    norm_num [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      dz,d12,d11,d10,d9,d7]; ring_nf; simp
  obtain ⟨dc24,dc23,dc22,dc21,dc19⟩ := values
  have main (j : ℕ) (hj : j=27 ∨ j=29 ∨ j=30) : (x.rem p).coeff j=p.coeff j-(x.c*x.d^2).coeff j := by
    have tot := dh.mul (ch.mul ch)
    have hnext : (x.d*(x.c*x.c)).coeff 27=0 := by
      have eq := tot.next
      rw [nextCoeff_of_natDegree_pos (by have := tot.deg; omega),tot.deg] at eq
      simpa using eq
    unfold BPoint.rem
    rw [peel_preserve _ _ _ _ le_rfl _,coeff_sub]
    intro f hf; right
    have mem : ∀ f ∈ bBasis x.c x.d, f.coeff j=0 := by
      rcases hj with rfl|rfl|rfl <;> simp only [bBasis,List.forall_mem_cons]
      all_goals repeat' apply And.intro
      all_goals first | exact hnext | (solve | apply coeff_eq_zero_of_natDegree_lt; norm_num [natDegree_mul,ch.monic.ne_zero,dh.monic.ne_zero,ch.deg,dh.deg]) | simp
    exact mem _ hf
  rw [main 30 (by simp),main 29 (by simp),main 27 (by simp)]
  rw [show (x.c*x.d^2).coeff 30 = 3*x.u+2*x.s by
        rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        norm_num [Finset.sum_range_succ,cz,d2z,c8,c7,c6,dc24,dc23,dc22]; ring,
      show (x.c*x.d^2).coeff 29 = 3*x.v+2*x.t by
        rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        norm_num [Finset.sum_range_succ,cz,d2z,c8,c7,c6,c5,dc24,dc23,dc22,dc21]; ring]
  simp only [true_and,sub_right_inj]
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [Finset.sum_range_succ,cz,d2z,c8,c7,c6,c5,c3,dc24,dc23,dc22,dc21,dc19]; ring

/-- Increment d6, d5, or d3 by z. Its highest changed nonpivot row has
coefficient shift 2z; all rows above it stay fixed. -/
private theorem upper_step (x y : BPoint) (p : ℝ[X]) (k : ℕ) (hk : k=6 ∨ k=5 ∨ k=3) (z : ℝ)
    (cy : y.c=x.c) (dy : y.d=x.d+C z*X^k) :
    (∀ j : ℕ, 20+k < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧
    (y.rem p).coeff (20+k)=(x.rem p).coeff (20+k)-2*z := by
  obtain ⟨h₀,h₁,h₂,h₄,v₀,v₁,v₂,v₄,R,hR,rep⟩ := decompose x p
  let a := x.coeffA p
  let H := low h₀ h₁ h₂ h₄
  let V := low v₀ v₁ v₂ v₄
  let F := C a*x.c^2 + x.c*H + V
  let U : ℝ[X] := C z*X^k
  let L := x.c*U^2+U*F
  let M := C (2*z)*((x.c*x.d)*X^k)+L
  have ⟨one,xx,x2,x4,cg⟩ := inW5 y.c
  rw [← cy] at hR
  have hu : C a*y.c+H ∈ W5 y.c := (W5 _).add_mem (scaled _ cg) (lowMem one xx x2 x4 h₀ h₁ h₂ h₄)
  have hv : V ∈ W5 y.c := lowMem one xx x2 x4 v₀ v₁ v₂ v₄
  have eq : y.rem p=x.rem p-(peel (bBasis y.c y.d) M).2 := by
    have hid : p-y.c*y.d^2 = (y.d*(y.c*(C a*y.c+H)+V)+R)+x.rem p-M := by
      change p=x.c*x.d^2+x.d*F+R+x.rem p at rep
      conv_lhs => rw [rep]
      simp only [M,L,U,F,cy,dy,map_mul,map_ofNat]; ring
    change (peel (bBasis y.c y.d) (p-y.c*y.d^2)).2=_
    rw [hid,peel_sub_snd,peel_add_snd,zero_readout y hu hv hR,zero_add,fixed_rem]
  obtain ⟨ch,dh⟩ := x.topPair
  have dc := ch.deg
  have dd := dh.deg
  have dF : F.natDegree≤16 := by
    have hh : H.natDegree≤4 := by dsimp only [H,low]; compute_degree!
    have vv : V.natDegree≤4 := by dsimp only [V,low]; compute_degree!
    dsimp only [F]; compute_degree; omega
  have dU : U.natDegree≤k := (natDegree_C_mul_le ..).trans (by simp)
  have dL : L.natDegree<20+k := by
    dsimp only [L]; compute_degree; rcases hk with rfl|rfl|rfl <;> omega
  have dM : M.natDegree≤20+k := by
    dsimp only [M]; compute_degree; omega
  have lead : (x.c*x.d).coeff 20=1 := by
    have top := ch.mul dh
    rw [← show (x.c*x.d).natDegree=20 from top.deg,coeff_natDegree,top.monic.leadingCoeff]
  have prevent := (basis_degree_list y (fun i=>20+k < i ∨ i < 20+k)).mpr (by rcases hk with rfl|rfl|rfl <;> decide)
  refine ⟨fun j hi => by rw [eq,coeff_sub,bounded_high y _ _ dM j hi,sub_zero],?_⟩
  rw [eq,coeff_sub,peel_preserve _ _ _ _ dM (fun f hf => (prevent f hf).imp id coeff_eq_zero_of_natDegree_lt)]
  dsimp only [M]
  rw [coeff_add,coeff_C_mul,coeff_mul_X_pow,coeff_eq_zero_of_natDegree_lt dL,lead,mul_one,add_zero]

/-! ### The six-coordinate real inverse -/

structure SixCoordinates where
  u : ℝ
  v : ℝ
  b₄ : ℝ
  b₂ : ℝ
  d₈ : ℝ
  d₄ : ℝ

def BPoint.free (x : BPoint) : SixCoordinates := ⟨x.u,x.v,x.b₄,x.b₂,x.d₈,x.d₄⟩

def startPoint (p : ℝ[X]) (f : SixCoordinates) : BPoint :=
  let d10 := (p.coeff 30-f.u)/2
  let d9 := (p.coeff 29-f.v)/2
  let w := (p.coeff 27-4*(f.u*d9+f.v*d10)+4*f.u*f.v-2*d10*d9)/3
  ⟨f.u,f.v,w,d10-f.u,d9-f.v,0,0,f.b₂,f.b₄,f.d₈,0,0,f.d₄,0,0,0,0⟩

def BPoint.add6 (x : BPoint) (z : ℝ) := {x with d₆:=x.d₆+z}
def BPoint.add5 (x : BPoint) (z : ℝ) := {x with d₅:=x.d₅+z}
def BPoint.add3 (x : BPoint) (z : ℝ) := {x with d₃:=x.d₃+z}
def BPoint.addC1 (x : BPoint) (z : ℝ) :=
  {x with b₁:=x.b₁+z,d₅:=x.d₅-z/2,d₃:=x.d₃-x.s*z/2}

def StepAt (x y : BPoint) (p : ℝ[X]) (n : ℕ) (response : ℝ) : Prop :=
  (∀ j : ℕ, n < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧
    (y.rem p).coeff n=(x.rem p).coeff n-response

theorem step6 (x : BPoint) (p : ℝ[X]) (z : ℝ) : StepAt x (x.add6 z) p 26 (2*z) := by
  apply upper_step x (x.add6 z) p 6 (Or.inl rfl) z rfl
  simp only [BPoint.d,BPoint.add6,twelve,map_add]; ring

theorem step5 (x : BPoint) (p : ℝ[X]) (z : ℝ) : StepAt x (x.add5 z) p 25 (2*z) := by
  apply upper_step x (x.add5 z) p 5 (Or.inr (Or.inl rfl)) z rfl
  simp only [BPoint.d,BPoint.add5,twelve,map_add]; ring

theorem step3 (x : BPoint) (p : ℝ[X]) (z : ℝ) : StepAt x (x.add3 z) p 23 (2*z) := by
  apply upper_step x (x.add3 z) p 3 (Or.inr (Or.inr rfl)) z rfl
  simp only [BPoint.d,BPoint.add3,twelve,map_add]; ring

theorem stepC (x : BPoint) (p : ℝ[X]) (z : ℝ) : StepAt x (x.addC1 z) p 19 (z*x.e.coeff 6) := by
  have shift := c1_shift p x.u x.v x.w x.s x.t x.b₀ x.b₁ x.b₂ x.b₄ x.d₈ x.d₆ x.d₅ x.d₄ x.d₃ x.d₂ x.d₁ x.d₀ z
  constructor
  · intro j hj
    have he := shift j hj.le
    dsimp only at he
    rw [ite_eq_right (ne_of_gt hj),sub_zero] at he
    dsimp only [BPoint.rem,BPoint.c,BPoint.d,BPoint.addC1]
    exact he
  · rw [x.eSix]
    have he := shift 19 le_rfl
    dsimp only at he
    rw [ite_eq_left (rfl : (19:ℕ) = 19)] at he
    dsimp only [BPoint.rem,BPoint.c,BPoint.d,BPoint.addC1]
    exact he

def solveUpper (p : ℝ[X]) (f : SixCoordinates) : BPoint :=
  let x := startPoint p f
  let y := x.add6 ((x.rem p).coeff 26/2)
  let z := y.add5 ((y.rem p).coeff 25/2)
  z.add3 ((z.rem p).coeff 23/2)

def solve19 (p : ℝ[X]) (x : BPoint) : BPoint := x.addC1 ((x.rem p).coeff 19/x.e.coeff 6)

def solveMiddle (p : ℝ[X]) (x : BPoint) : BPoint :=
  let r := x.rem p
  let b := (r.coeff 15-2*x.v*r.coeff 18-2*x.u*r.coeff 17)/x.lambda
  x.middle b ((r.coeff 18-x.e.coeff 6*b)/x.coeffA p) ((r.coeff 17-x.e.coeff 5*b)/x.coeffA p)

def solve11 (p : ℝ[X]) (x : BPoint) : BPoint :=
  x.shiftConstant ((x.rem p).coeff 11/(x.coeffA p*x.delta))

def sixPoint (p : ℝ[X]) (f : SixCoordinates) : BPoint :=
  solve11 p (solveMiddle p (solve19 p (solveUpper p f)))

def sixRows : List ℕ := [10,9,7,6,5,3]

def StrongAt (x : BPoint) (p : ℝ[X]) : Prop :=
  x.delta≠0 ∧ x.e.coeff 6≠0 ∧ x.lambda≠0 ∧ x.coeffA p≠0

/-- All four guards used by the explicit inverse, along with the six final
coefficient equations. There are six real coordinates in f. -/
def SixAccepts (p : ℝ[X]) (f : SixCoordinates) : Prop :=
  let a := solveUpper p f
  let b := solve19 p a
  let c := solveMiddle p b
  a.e.coeff 6≠0 ∧ b.lambda≠0 ∧ b.coeffA p≠0 ∧ c.delta≠0 ∧ c.coeffA p≠0 ∧
    ∀ j ∈ sixRows, ((solve11 p c).rem p).coeff j=0

def Clear (x : BPoint) (p : ℝ[X]) (rows : List ℕ) : Prop := ∀ i ∈ rows, (x.rem p).coeff i=0

theorem StepAt.clear {x y : BPoint} {p : ℝ[X]} {n : ℕ} {z : ℝ} {rows : List ℕ}
    (step : StepAt x y p n z) (hi : ∀ i∈rows, n < i) :
    Clear y p rows ↔ Clear x p rows := by
  constructor <;> intro hz i mem
  · rw [← step.1 i (hi i mem)]; exact hz i mem
  · rw [step.1 i (hi i mem)]; exact hz i mem

theorem StepAt.insert {x y : BPoint} {p : ℝ[X]} {n : ℕ} {z : ℝ} {rows : List ℕ}
    (step : StepAt x y p n z) (hi : ∀ i∈rows, n < i)
    (hz : z=(x.rem p).coeff n) (h : Clear x p rows) : Clear y p (n::rows) := by
  intro i hi'
  rcases List.mem_cons.mp hi' with rfl|tail
  · rw [step.2,hz,sub_self]
  · exact (step.clear hi).mpr h i tail

private theorem half_eq (z : ℝ) : 2*(z/2) = z := by ring

private theorem clear26 (x : BPoint) (p : ℝ[X]) (h : Clear x p [27,29,30]) :
    Clear (x.add6 ((x.rem p).coeff 26/2)) p [26,27,29,30] :=
  (step6 x p ((x.rem p).coeff 26/2)).insert (by decide) (half_eq _) h

private theorem clear25 (x : BPoint) (p : ℝ[X]) (h : Clear x p [26,27,29,30]) :
    Clear (x.add5 ((x.rem p).coeff 25/2)) p [25,26,27,29,30] :=
  (step5 x p ((x.rem p).coeff 25/2)).insert (by decide) (half_eq _) h

private theorem clear23 (x : BPoint) (p : ℝ[X]) (h : Clear x p [25,26,27,29,30]) :
    Clear (x.add3 ((x.rem p).coeff 23/2)) p [23,25,26,27,29,30] :=
  (step3 x p ((x.rem p).coeff 23/2)).insert (by decide) (half_eq _) h

private theorem clear_initial (p : ℝ[X]) (f : SixCoordinates) :
    Clear (startPoint p f) p [27,29,30] := by
  obtain ⟨h30,h29,h27⟩ := upper_heads (startPoint p f) p
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · rw [h27]; dsimp only [startPoint]; ring
  · rw [h29]; dsimp only [startPoint]; ring
  · rw [h30]; dsimp only [startPoint]; ring

theorem solveUpper_clear (p : ℝ[X]) (f : SixCoordinates) :
    Clear (solveUpper p f) p [23,25,26,27,29,30] := by
  unfold solveUpper
  dsimp only
  exact clear23 _ p (clear25 _ p (clear26 _ p (clear_initial p f)))

theorem solve19_clear (p : ℝ[X]) (x : BPoint) (t : x.e.coeff 6≠0)
    (h : Clear x p [23,25,26,27,29,30]) :
    Clear (solve19 p x) p [19,23,25,26,27,29,30] :=
  (stepC x p _).insert (by decide) (div_mul_cancel₀ _ t) h

theorem lambda_formula (x : BPoint) :
    x.lambda=x.e.coeff 3+(x.u+x.s-2*x.u)*x.e.coeff 5+(x.v+x.t-2*x.v)*x.e.coeff 6 := by
  unfold BPoint.lambda; ring

theorem solveMiddle_clear (p : ℝ[X]) (x : BPoint) (hl : x.lambda≠0) (ha : x.coeffA p≠0)
    (h : Clear x p [19,23,25,26,27,29,30]) :
    Clear (solveMiddle p x) p [15,17,18,19,23,25,26,27,29,30] := by
  let r := x.rem p
  let b := (r.coeff 15-2*x.v*r.coeff 18-2*x.u*r.coeff 17)/x.lambda
  let e₂ := (r.coeff 18-x.e.coeff 6*b)/x.coeffA p
  let e₁ := (r.coeff 17-x.e.coeff 5*b)/x.coeffA p
  have ⟨hi,h18,h17,h15⟩ := middle_rows x p b e₂ e₁
  have ⟨a,b',c⟩ := (affine_rows_iff (x.coeffA p) (x.e.coeff 6) (x.e.coeff 5) (x.e.coeff 3)
    (x.u+x.s) (x.v+x.t) x.u x.v b e₂ e₁ (r.coeff 18) (r.coeff 17) (r.coeff 15) ha
    (lambda_formula x ▸ hl)).mpr ⟨by rw [← lambda_formula],rfl,rfl⟩
  change Clear (x.middle b e₂ e₁) p _
  intro i mem
  simp only [List.mem_cons] at mem
  rcases mem with rfl|rfl|rfl|tail
  · exact h15.trans (sub_eq_zero.mpr c)
  · exact h17.trans (sub_eq_zero.mpr b')
  · exact h18.trans (sub_eq_zero.mpr a)
  · rw [hi i (by rcases tail with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hh <;> first | decide | contradiction)]
    exact h i (by simpa only [List.mem_cons] using tail)

theorem solve11_clear (p : ℝ[X]) (x : BPoint) (hd : x.delta≠0) (ha : x.coeffA p≠0)
    (h : Clear x p [15,17,18,19,23,25,26,27,29,30]) :
    Clear (solve11 p x) p [11,15,17,18,19,23,25,26,27,29,30] := by
  have ⟨hi,he⟩ := constant_rows x p ((x.rem p).coeff 11/(x.coeffA p*x.delta))
  apply (show StepAt x (solve11 p x) p 11 _ from ⟨hi,he⟩).insert (by decide) _ h
  exact mul_div_cancel₀ _ (mul_ne_zero ha hd)

theorem accepted_rem (p : ℝ[X]) (hp : p.natDegree≤32) (hm : p.coeff 32=1) (hc : p.coeff 31=0)
    (f : SixCoordinates) (h : SixAccepts p f) : (sixPoint p f).rem p=0 := by
  obtain ⟨ht,hl,ha,hd,ha',six⟩ := h
  have main := solve11_clear p _ hd ha' (solveMiddle_clear p _ hl ha (solve19_clear p _ ht (solveUpper_clear p f)))
  let x := sixPoint p f
  apply (zero_iff_seventeen p hp hm hc x.u x.v x.w x.s x.t x.b₀ x.b₁ x.b₂ x.b₄ x.d₈ x.d₆ x.d₅ x.d₄ x.d₃ x.d₂ x.d₁ x.d₀).mpr
  intro i mem
  change (x.rem p).coeff i=0
  change Clear x p [11,15,17,18,19,23,25,26,27,29,30] at main
  change Clear x p sixRows at six
  have cover : ∀ j ∈ solvedRows ++ sevenRows,
      j ∈ [11,15,17,18,19,23,25,26,27,29,30] ∨ j ∈ sixRows := by decide
  rcases cover i mem with yes|yes
  · exact main _ yes
  · exact six _ yes

end
end MultiplicationBudget.Degree32BLinear
