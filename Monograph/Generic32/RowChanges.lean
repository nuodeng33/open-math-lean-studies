module

public import Generic32.Guard

@[expose] public section

namespace MultiplicationBudget.Degree32BLinear
open Polynomial MultiplicationBudget.Normal
set_option maxHeartbeats 3000000
noncomputable section

/-! ### Changes to the octic constant and the two low degree-twelve weights -/

structure BPoint where
  u : ℝ
  v : ℝ
  w : ℝ
  s : ℝ
  t : ℝ
  b₀ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  b₄ : ℝ
  d₈ : ℝ
  d₆ : ℝ
  d₅ : ℝ
  d₄ : ℝ
  d₃ : ℝ
  d₂ : ℝ
  d₁ : ℝ
  d₀ : ℝ

namespace BPoint
def c (x : BPoint) := oct x.u x.v x.w + low x.b₀ x.b₁ x.b₂ x.b₄
def d (x : BPoint) := twelve x.u x.v x.w x.s x.t x.d₈ x.d₆ x.d₅ x.d₄ x.d₃ x.d₂ x.d₁ x.d₀
def rem (x : BPoint) (p : ℝ[X]) := (peel (bBasis x.c x.d) (p-x.c*x.d^2)).2
def coeffA (x : BPoint) (p : ℝ[X]) := (p-x.c*x.d^2).coeff 28
def delta (x : BPoint) := prefixDelta x.u x.v x.w x.s x.t
def q (x : BPoint) := x.d₈-x.b₄-x.u*x.s
def quartic (x : BPoint) := X^4+C x.s*X^2+C x.t*X+C x.q
def e (x : BPoint) := x.d-x.c*x.quartic
def lambda (x : BPoint) := x.e.coeff 3+(x.s-x.u)*x.e.coeff 5+(x.t-x.v)*x.e.coeff 6

theorem topPair (x : BPoint) : Top x.c 8 0 ∧ Top x.d 12 0 := normal_top ..

theorem dtable (x : BPoint) :
    x.d.coeff 12=1 ∧ x.d.coeff 11=0 ∧ x.d.coeff 10=x.u+x.s ∧ x.d.coeff 9=x.v+x.t := by
  simp only [d,twelve,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num

theorem ctable (x : BPoint) :
    x.c.coeff 8=1 ∧ x.c.coeff 7=0 ∧ x.c.coeff 6=x.u ∧ x.c.coeff 5=x.v := by
  simp only [c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num

private theorem eform (x : BPoint) :
    x.e = C (x.d₆-x.b₂-x.b₄*x.s-x.v*x.t-x.u*x.q)*X^6 +
    C (x.d₅-x.b₁-x.w*x.s-x.b₄*x.t-x.v*x.q)*X^5+C (x.d₄-x.b₀-x.b₂*x.s-x.w*x.t-x.b₄*x.q)*X^4+
    C (x.d₃-x.b₁*x.s-x.b₂*x.t-x.w*x.q)*X^3+C (x.d₂-x.b₀*x.s-x.b₁*x.t-x.b₂*x.q)*X^2+
    C (x.d₁-x.b₀*x.t-x.b₁*x.q)*X+C (x.d₀-x.b₀*x.q) := by
  simp only [e,d,c,quartic,q,oct,low,twelve,map_sub,map_add,map_mul]; ring

theorem eDegree (x : BPoint) : x.e.natDegree ≤ 6 := by rw [eform]; compute_degree!

theorem eSix (x : BPoint) : x.e.coeff 6=tSix x.u x.v x.s x.t x.b₂ x.b₄ x.d₈ x.d₆ := by
  rw [eform]; simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,tSix,q]; norm_num

theorem eFive (x : BPoint) : x.e.coeff 5=x.d₅-x.b₁-x.w*x.s-x.b₄*x.t-x.v*x.q := by
  rw [eform]; simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num

theorem eThree (x : BPoint) : x.e.coeff 3=x.d₃-x.b₁*x.s-x.b₂*x.t-x.w*x.q := by
  rw [eform]; simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X]; norm_num

end BPoint

theorem peel_add_snd (fs : List ℝ[X]) (p q : ℝ[X]) :
    (peel fs (p+q)).2=(peel fs p).2+(peel fs q).2 := by
  induction fs generalizing p q with
  | nil => rfl
  | cons f fs ih =>
    simp only [peel,coeff_add,add_smul]
    rw [show p+q-(p.coeff f.natDegree • f+q.coeff f.natDegree • f) =
      (p-p.coeff f.natDegree • f)+(q-q.coeff f.natDegree • f) by abel,ih]

theorem peel_sub_snd (fs : List ℝ[X]) (p q : ℝ[X]) :
    (peel fs (p-q)).2=(peel fs p).2-(peel fs q).2 := by
  have eq := peel_add_snd fs (p-q) q
  rw [sub_add_cancel] at eq
  rw [eq]; abel

theorem peel_preserve (fs : List ℝ[X]) (p : ℝ[X]) (j N : ℕ) (bound : p.natDegree ≤ N)
    (protect : ∀ f ∈ fs, N < f.natDegree ∨ f.coeff j=0) : (peel fs p).2.coeff j=p.coeff j := by
  induction fs generalizing p with
  | nil => rfl
  | cons f fs ih =>
    have cond := protect _ (List.mem_cons_self ..)
    have next := fun g hg => protect g (List.mem_cons_of_mem f hg)
    by_cases hf : N < f.natDegree
    · simp only [peel,coeff_eq_zero_of_natDegree_lt (bound.trans_lt hf),zero_smul,sub_zero,ih p bound next]
    · have bnd : (p-p.coeff f.natDegree • f).natDegree ≤ N :=
        (natDegree_sub_le ..).trans (max_le bound ((natDegree_smul_le _ _).trans (le_of_not_gt hf)))
      simp only [peel,ih _ bnd next,coeff_sub,AddMonoidAlgebra.coeff_smul_apply,cond.resolve_left hf,smul_zero,sub_zero]

def pivDegrees : List ℕ := [28,24,22,21,20,16,14,13,12,8,4,2,1,0]

theorem basis_degree_list (x : BPoint) (P : ℕ → Prop) :
    (∀ f ∈ bBasis x.c x.d, P f.natDegree) ↔ ∀ i ∈ pivDegrees, P i := by
  obtain ⟨ch,dh⟩ := x.topPair
  norm_num [bBasis,pivDegrees,List.forall_mem_cons,natDegree_mul,ch.monic.ne_zero,dh.monic.ne_zero,ch.deg,dh.deg]

theorem fixed_rem (x y : BPoint) (p : ℝ[X]) : (peel (bBasis y.c y.d) (x.rem p)).2=x.rem p := by
  have ch := x.topPair.1
  have dh := x.topPair.2
  have piv := peel_pivots _ (p-x.c*x.d^2) (bBasis_echelon _ _ ch.monic dh.monic ch.deg dh.deg)
  have hx := (basis_degree_list x (fun j => (x.rem p).coeff j=0)).mp piv
  have hy := (basis_degree_list y (fun j => (x.rem p).coeff j=0)).mpr hx
  have zeroList (fs : List ℝ[X]) (f : ℝ[X]) (hz : ∀ g ∈ fs, f.coeff g.natDegree=0) :
      (peel fs f).2=f := by
    induction fs with
    | nil => rfl
    | cons g fs ih => simp only [peel,hz g (by simp),zero_smul,sub_zero,ih (fun v hv => hz v (by simp [hv]))]
  exact zeroList _ _ hy

theorem zero_readout (x : BPoint) {U V R : ℝ[X]}
    (hU : U ∈ W5 x.c) (hV : V ∈ W5 x.c) (hR : R ∈ W5 x.c) :
    (peel (bBasis x.c x.d) (x.d*(x.c*U+V)+R)).2=0 := by
  obtain ⟨w,hw,eq⟩ := fourteen hU hV hR (d:=x.d) (by rfl)
  have e : x.d*(x.c*U+V)+R=linearPart (bBasis x.c x.d) w := by linear_combination eq
  have ⟨c,d⟩ := x.topPair
  exact (peel_zero_iff _ _ (bBasis_echelon _ _ c.monic d.monic c.deg d.deg)).mpr ⟨w,hw,e⟩

/-- Extract the original highest pivot and three low-degree linear forms.
The residual may be arbitrary; this is an exact decomposition for every target. -/
theorem decompose (x : BPoint) (p : ℝ[X]) :
    ∃ h₀ h₁ h₂ h₄ v₀ v₁ v₂ v₄ : ℝ, ∃ R ∈ W5 x.c,
    p=x.c*x.d^2 + x.d*(C (x.coeffA p)*x.c^2+x.c*low h₀ h₁ h₂ h₄+low v₀ v₁ v₂ v₄)+R+x.rem p := by
  let fs := bBasis x.c x.d
  let z := peel fs (p-x.c*x.d^2)
  let ws := z.1
  have hz : ws.length=14 := peel_length ..
  have id := peel_identity fs (p-x.c*x.d^2)
  change p-x.c*x.d^2 = linearPart fs ws + x.rem p at id
  have ha : ws.head? = some (x.coeffA p) := by
    obtain ⟨ch,dh⟩ := x.topPair
    simp [ws,z,fs,bBasis,peel, BPoint.coeffA, natDegree_mul,ch.monic.ne_zero,dh.monic.ne_zero,ch.deg,dh.deg]
  clear_value ws
  rcases ws with _ | ⟨a,ws⟩ <;> simp at hz
  simp at ha; subst a
  rcases ws with _ | ⟨h₄,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨h₂,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨h₁,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨h₀,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨v₄,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨v₂,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨v₁,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨v₀,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨rc,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨r₄,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨r₂,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨r₁,ws⟩ <;> simp at hz
  rcases ws with _ | ⟨r₀,ws⟩ <;> simp at hz
  subst ws
  have ⟨one,xx,x2,x4,hc⟩ := inW5 x.c
  refine ⟨h₀,h₁,h₂,h₄,v₀,v₁,v₂,v₄,C rc*x.c+low r₀ r₁ r₂ r₄,
    (W5 x.c).add_mem (scaled _ hc) (lowMem one xx x2 x4 r₀ r₁ r₂ r₄),?_⟩
  simp only [fs,bBasis,linearPart,smul_eq_C_mul] at id
  simp only [low]; linear_combination id

private theorem member5 {c g r : ℝ[X]} (hc : c ∈ W5 g) (hr : r ∈ W5 c) : r ∈ W5 g := by
  obtain ⟨a,b,e,f,k,rfl⟩ := repr5 hr
  have ⟨one,xx,x2,x4,_⟩ := inW5 g
  exact (W5 g).add_mem (lowMem one xx x2 x4 a b e f) (scaled _ hc)

private theorem change_middle (x y : BPoint) (p U : ℝ[X]) (b : ℝ)
    (cy : y.c=x.c+C b) (dy : y.d=x.d+U) (hU : U ∈ W5 y.c) (du : U.natDegree ≤ 2) :
    ∃ L : ℝ[X], L.natDegree≤14 ∧ y.rem p = x.rem p -
      (peel (bBasis y.c y.d) (C b*x.d*x.e+C (x.coeffA p)*U*x.c^2+L)).2 := by
  obtain ⟨h₀,h₁,h₂,h₄,v₀,v₁,v₂,v₄,R,hR,rep⟩ := decompose x p
  let H := low h₀ h₁ h₂ h₄
  let V := low v₀ v₁ v₂ v₄
  let G := C (x.coeffA p)*x.c+H-C b*x.quartic
  let L := U*(x.c*H+V-C b*x.c*x.quartic)-y.c*U^2
  have ⟨one,xx,x2,x4,cg⟩ := inW5 y.c
  have xc : x.c ∈ W5 y.c := by rw [show x.c=y.c-C b by rw [cy]; abel]; exact (W5 _).sub_mem cg (scalarMem _ one)
  have xq : x.quartic ∈ W5 y.c := by
    unfold BPoint.quartic
    exact (W5 _).add_mem ((W5 _).add_mem ((W5 _).add_mem x4 (scaled _ x2)) (scaled _ xx)) (scalarMem _ one)
  have hg : G ∈ W5 y.c := (W5 _).sub_mem ((W5 _).add_mem (scaled _ xc) (lowMem one xx x2 x4 h₀ h₁ h₂ h₄)) (scaled _ xq)
  have hu' : G-C 2*U ∈ W5 y.c := (W5 _).sub_mem hg (scaled 2 hU)
  have hv' : V-C b*G ∈ W5 y.c := (W5 _).sub_mem (lowMem one xx x2 x4 v₀ v₁ v₂ v₄) (scaled _ hg)
  have hid : p-y.c*y.d^2 =
      (y.d*(y.c*(G-C 2*U)+(V-C b*G))+R)+x.rem p-
      (C b*x.d*x.e+C (x.coeffA p)*U*x.c^2+L) := by
    change p=x.c*x.d^2+x.d*(C (x.coeffA p)*x.c^2+x.c*H+V)+R+x.rem p at rep
    conv_lhs => rw [rep]
    simp only [L,G,BPoint.e,cy,dy,map_ofNat]; ring
  have dc := x.topPair.1.deg
  have dc' := y.topPair.1.deg
  have vdeg : V.natDegree≤4 := by dsimp [V,low]; compute_degree!
  have hdeg : H.natDegree≤4 := by dsimp [H,low]; compute_degree!
  have qdeg : x.quartic.natDegree≤4 := by unfold BPoint.quartic; compute_degree!
  refine ⟨L,?_,?_⟩
  · dsimp only [L]; compute_degree; omega
  · unfold BPoint.rem
    rw [hid,peel_sub_snd,peel_add_snd,zero_readout y hu' hv' (member5 xc hR),zero_add,fixed_rem]; rfl

private theorem convolution_tables (x : BPoint) :
    (x.d*x.e).coeff 18=x.e.coeff 6 ∧ (x.d*x.e).coeff 17=x.e.coeff 5 ∧
    (x.d*x.e).coeff 15=x.e.coeff 3+(x.u+x.s)*x.e.coeff 5+(x.v+x.t)*x.e.coeff 6 ∧
    (x.c^2).coeff 16=1 ∧ (x.c^2).coeff 15=0 ∧ (x.c^2).coeff 14=2*x.u ∧ (x.c^2).coeff 13=2*x.v := by
  obtain ⟨d12,d11,d10,d9⟩ := x.dtable
  obtain ⟨c8,c7,c6,c5⟩ := x.ctable
  have dz (i : ℕ) (hi : 12 < i) : x.d.coeff i=0 := coeff_eq_zero_of_natDegree_lt (x.topPair.2.deg.trans_lt hi)
  have cz (i : ℕ) (hi : 8 < i) : x.c.coeff i=0 := coeff_eq_zero_of_natDegree_lt (x.topPair.1.deg.trans_lt hi)
  have ez (i : ℕ) (hi : 6 < i) : x.e.coeff i=0 := coeff_eq_zero_of_natDegree_lt (x.eDegree.trans_lt hi)
  norm_num [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    d12,d11,d10,d9,c8,c7,c6,c5,dz,cz,ez]; ring_nf; simp

/-- With input degree at most 18, only the degree-16 pivot can affect a lower
row among 15,17,18. Its predecessor coefficient vanishes by centering. -/
private theorem middle_unchanged (x : BPoint) (P : ℝ[X]) (deg : P.natDegree≤18)
    (j : ℕ) (hj : j=15 ∨ j=17 ∨ j=18) :
    (peel (bBasis x.c x.d) P).2.coeff j=P.coeff j := by
  obtain ⟨c,d⟩ := x.topPair
  apply peel_preserve _ _ _ _ deg
  have d11 := x.dtable.2.1
  rcases hj with rfl|rfl|rfl <;> simp only [bBasis,List.forall_mem_cons]
  all_goals repeat' apply And.intro
  all_goals first
    | (solve | left; norm_num [natDegree_mul,c.monic.ne_zero,d.monic.ne_zero,c.deg,d.deg])
    | (solve | right; apply coeff_eq_zero_of_natDegree_lt; norm_num [natDegree_mul,c.monic.ne_zero,d.monic.ne_zero,c.deg,d.deg])
    | right; simpa only [show (15:ℕ)=11+4 by decide,coeff_mul_X_pow] using d11
    | simp

theorem bounded_high (x : BPoint) (P : ℝ[X]) (N : ℕ) (hp : P.natDegree≤N) (i : ℕ) (hi : N < i) :
    (peel (bBasis x.c x.d) P).2.coeff i=0 := by
  rw [peel_preserve _ _ _ N hp (fun f _ => by
    by_cases h : N < f.natDegree
    · exact Or.inl h
    · exact Or.inr (coeff_eq_zero_of_natDegree_lt ((le_of_not_gt h).trans_lt hi)))]
  exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)

def BPoint.middle (x : BPoint) (b e₂ e₁ : ℝ) : BPoint :=
  {x with b₀:=x.b₀+b,d₂:=x.d₂+e₂,d₁:=x.d₁+e₁}

theorem middle_rows (x : BPoint) (p : ℝ[X]) (b e₂ e₁ : ℝ) :
    let y := x.middle b e₂ e₁
    let a := x.coeffA p
    let t₆ := x.e.coeff 6
    let t₅ := x.e.coeff 5
    let t₃ := x.e.coeff 3
    (∀ j : ℕ, 18 < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧
    (y.rem p).coeff 18=(x.rem p).coeff 18-(t₆*b+a*e₂) ∧
    (y.rem p).coeff 17=(x.rem p).coeff 17-(t₅*b+a*e₁) ∧
    (y.rem p).coeff 15=(x.rem p).coeff 15-
      ((t₃+(x.u+x.s)*t₅+(x.v+x.t)*t₆)*b+2*a*(x.v*e₂+x.u*e₁)) := by
  let y := x.middle b e₂ e₁
  let U : ℝ[X] := C e₂*X^2+C e₁*X
  have cy : y.c=x.c+C b := by dsimp only [y,BPoint.middle,BPoint.c,low]; rw [map_add]; abel
  have dy : y.d=x.d+U := by dsimp only [y,BPoint.middle,BPoint.d,twelve,low,U]; simp only [map_add]; ring
  have du : U.natDegree≤2 := by dsimp [U]; compute_degree!
  obtain ⟨one,xx,x2,_,_⟩ := inW5 y.c
  have um : U ∈ W5 y.c := (W5 _).add_mem (scaled _ x2) (scaled _ xx)
  obtain ⟨L,hl,rep⟩ := change_middle x y p U b cy dy um du
  let T := C b*x.d*x.e+C (x.coeffA p)*U*x.c^2
  have ddeg := x.topPair.2.deg
  have cdeg := x.topPair.1.deg
  have edeg := x.eDegree
  have cap : T.natDegree≤18 := by dsimp only [T]; compute_degree; omega
  have cap' : (T+L).natDegree≤18 := (natDegree_add_le ..).trans (max_le cap (by omega))
  change y.rem p=x.rem p-(peel (bBasis y.c y.d) (T+L)).2 at rep
  have mid (j : ℕ) (hj : j=15 ∨ j=17 ∨ j=18) :
      (y.rem p).coeff j=(x.rem p).coeff j-T.coeff j := by
    rw [rep,coeff_sub,middle_unchanged y _ cap' j hj,coeff_add,
      coeff_eq_zero_of_natDegree_lt (hl.trans_lt (by rcases hj with rfl|rfl|rfl <;> decide)),add_zero]
  obtain ⟨v18,v17,v15,c16,c15,c14,c13⟩ := convolution_tables x
  have M : T = C b*(x.d*x.e)+C (x.coeffA p)*(C e₂*(x.c^2*X^2)+C e₁*(x.c^2*X)) := by
    dsimp only [T,U]; ring
  dsimp only
  change (∀ j : ℕ, 18 < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧ _
  refine ⟨fun j h => by rw [rep,coeff_sub,bounded_high y _ 18 cap' j h,sub_zero],?_,?_,?_⟩
  all_goals change (y.rem p).coeff _ = _
  · rw [mid 18 (by simp),M]
    norm_num [coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,v18,c16,
      coeff_eq_zero_of_natDegree_lt (show (x.c^2).natDegree<17 by rw [natDegree_pow,cdeg]; decide)]; ring
  · rw [mid 17 (by simp),M]
    norm_num [coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,v17,c16,c15]; ring
  · rw [mid 15 (by simp),M]
    norm_num [coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,v15,c14,c13]; ring

/-! ### Changing the degree-twelve constant -/

private def divSquare (x : BPoint) : ℝ[X] :=
  low (2*x.b₄+x.u^2-x.d₈-(x.u-x.s)*(x.u+x.s)) (x.v-x.t) (x.u-x.s) 1

/-- After monic division of C² by D, its eleventh coefficient is Δ. -/
private theorem square_residue (x : BPoint) :
    (x.c^2-x.d*divSquare x).natDegree≤11 ∧
    (x.c^2-x.d*divSquare x).coeff 11=x.delta := by
  have dc := x.topPair.1.deg
  have dd := x.topPair.2.deg
  obtain ⟨d12,d11,d10,d9⟩ := x.dtable
  obtain ⟨c8,c7,c6,c5⟩ := x.ctable
  obtain ⟨_,_,_,c16,c15,c14,c13⟩ := convolution_tables x
  have cz (i : ℕ) (hi : 8 < i) : x.c.coeff i=0 := coeff_eq_zero_of_natDegree_lt (dc.trans_lt hi)
  have dz (i : ℕ) (hi : 12 < i) : x.d.coeff i=0 := coeff_eq_zero_of_natDegree_lt (dd.trans_lt hi)
  have c4 : x.c.coeff 4=x.b₄ := by simp only [BPoint.c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have c3 : x.c.coeff 3=x.w := by simp only [BPoint.c,oct,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have d8 : x.d.coeff 8=x.d₈ := by simp only [BPoint.d,twelve,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have d7 : x.d.coeff 7=x.w+x.u*x.t+x.v*x.s := by simp only [BPoint.d,twelve,low,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]; norm_num
  have pair : (x.c^2).coeff 12=2*x.b₄+x.u^2 ∧ (x.c^2).coeff 11=2*x.w+2*x.u*x.v := by
    norm_num [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,cz,c8,c7,c6,c5,c4,c3]; ring_nf; simp
  have J : x.d*divSquare x = C (2*x.b₄+x.u^2-x.d₈-(x.u-x.s)*(x.u+x.s))*x.d +
      C (x.v-x.t)*(x.d*X)+C (x.u-x.s)*(x.d*X^2)+x.d*X^4 := by
    simp only [divSquare,low,map_one]; ring
  have cap : (x.c^2-x.d*divSquare x).natDegree≤16 := by
    have jj : (divSquare x).natDegree≤4 := by unfold divSquare low; compute_degree!
    compute_degree; omega
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases h : 16 < i
    · exact coeff_eq_zero_of_natDegree_lt (cap.trans_lt h)
    · have le : i≤16 := le_of_not_gt h
      interval_cases i <;> rw [J] <;> simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X] <;>
        norm_num [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,
          c16,c15,c14,c13,pair.1,dz,d12,d11,d10,d9,d8] <;> ring
  · rw [J]
    simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X]
    norm_num [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,pair.2,d11,d10,d9,d7,BPoint.delta,prefixDelta]
    ring

private theorem quartic_residue (x : BPoint) (a b c e : ℝ) :
    (x.c*low a b c e-C e*x.d).natDegree≤10 := by
  have dc := x.topPair.1.deg
  have dd := x.topPair.2.deg
  have q : (low a b c e).natDegree≤4 := by unfold low; compute_degree!
  have bound : (x.c*low a b c e-C e*x.d).natDegree≤12 := by compute_degree; omega
  have exp : x.c*low a b c e = C a*x.c+C b*(x.c*X)+C c*(x.c*X^2)+C e*(x.c*X^4) := by
    unfold low; ring
  have cz (i : ℕ) (hi : 8 < i) : x.c.coeff i=0 := coeff_eq_zero_of_natDegree_lt (dc.trans_lt hi)
  obtain ⟨c8,c7,_,_⟩ := x.ctable
  obtain ⟨d12,d11,_,_⟩ := x.dtable
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases h : 12 < i
  · exact coeff_eq_zero_of_natDegree_lt (bound.trans_lt h)
  · have j : i≤12 := le_of_not_gt h
    interval_cases i <;> rw [exp] <;> norm_num [coeff_sub,coeff_add,coeff_C_mul,coeff_mul_X_pow',coeff_mul_X,cz,c8,c7,d12,d11]

def BPoint.shiftConstant (x : BPoint) (h : ℝ) : BPoint := {x with d₀:=x.d₀+h}

theorem constant_rows (x : BPoint) (p : ℝ[X]) (h : ℝ) :
    let y := x.shiftConstant h
    (∀ j : ℕ, 11 < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧
    (y.rem p).coeff 11=(x.rem p).coeff 11-x.coeffA p*x.delta*h := by
  let y := x.shiftConstant h
  have cy : y.c=x.c := rfl
  have dy : y.d=x.d+C h := by dsimp only [y,BPoint.shiftConstant,BPoint.d,twelve,low]; simp only [map_add]; abel
  obtain ⟨h₀,h₁,h₂,h₄,v₀,v₁,v₂,v₄,R,hR,rep⟩ := decompose x p
  let H := low h₀ h₁ h₂ h₄
  let V := low v₀ v₁ v₂ v₄
  let a := x.coeffA p
  let J := divSquare y
  let K := y.c^2-y.d*J
  let L := C h*(y.c*H-C h₄*y.d + V) - y.c*(C h)^2
  have ⟨one,xx,x2,x4,cg⟩ := inW5 y.c
  have jm : J ∈ W5 y.c := lowMem one xx x2 x4 _ _ _ _
  have hu : C a*y.c+H-C (2*h) ∈ W5 y.c := (W5 _).sub_mem ((W5 _).add_mem (scaled _ cg)
    (lowMem one xx x2 x4 h₀ h₁ h₂ h₄)) (scalarMem _ one)
  have hv : V-C (a*h)*J-C (h*h₄) ∈ W5 y.c := (W5 _).sub_mem ((W5 _).sub_mem
    (lowMem one xx x2 x4 v₀ v₁ v₂ v₄) (scaled _ jm)) (scalarMem _ one)
  let S := y.d*(y.c*(C a*y.c+H-C (2*h))+(V-C (a*h)*J-C (h*h₄)))+R
  have hid : p-y.c*y.d^2 = S+x.rem p-(C (a*h)*K+L) := by
    change p=x.c*x.d^2+x.d*(C a*x.c^2+x.c*H+V)+R+x.rem p at rep
    conv_lhs => rw [rep]
    simp only [S,K,L,cy,dy,map_mul,map_ofNat]; ring
  have eq : y.rem p=x.rem p-(peel (bBasis y.c y.d) (C (a*h)*K+L)).2 := by
    unfold BPoint.rem
    rw [hid,peel_sub_snd,peel_add_snd,zero_readout y hu hv hR,zero_add,fixed_rem]; rfl
  have kbound : K.natDegree≤11 := (square_residue y).1
  have tbound : (y.c*H-C h₄*y.d).natDegree≤10 := quartic_residue y h₀ h₁ h₂ h₄
  have vbound : V.natDegree≤4 := by dsimp only [V,low]; compute_degree!
  have dc := y.topPair.1.deg
  have lbound : L.natDegree≤10 := by
    have cap := (natDegree_add_le (y.c*H-C h₄*y.d) V).trans (max_le tbound (vbound.trans (by decide : 4≤10)))
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le _ _).trans cap)
      (by compute_degree; omega))
  have total : (C (a*h)*K+L).natDegree≤11 := (natDegree_add_le ..).trans
    (max_le ((natDegree_C_mul_le _ _).trans kbound) (lbound.trans (by decide)))
  dsimp only
  change (∀ j : ℕ, 11 < j → (y.rem p).coeff j=(x.rem p).coeff j) ∧ _
  refine ⟨fun j hi => by rw [eq,coeff_sub,bounded_high y _ 11 total j hi,sub_zero],?_⟩
  have fix : ∀ f ∈ bBasis y.c y.d, 11 < f.natDegree ∨ f.coeff 11=0 := by
    have degrees := (basis_degree_list y (fun j=>11 < j ∨ j < 11)).mpr (by decide)
    intro f hf; rcases degrees f hf with gt|lt
    · exact Or.inl gt
    · exact Or.inr (coeff_eq_zero_of_natDegree_lt lt)
  change (y.rem p).coeff 11=_
  rw [eq,coeff_sub,peel_preserve _ _ 11 11 total fix,coeff_add,
    coeff_eq_zero_of_natDegree_lt (lbound.trans_lt (by decide : 10<11)),add_zero,coeff_C_mul]
  change _ - a*h*K.coeff 11 = _
  rw [show K.coeff 11=y.delta from (square_residue y).2]
  change _-a*h*x.delta = _-a*x.delta*h
  ring

end
end MultiplicationBudget.Degree32BLinear
