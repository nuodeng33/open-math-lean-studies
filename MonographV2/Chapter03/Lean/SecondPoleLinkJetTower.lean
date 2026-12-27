import SecondFiniteScaleJetSound
import SecondFiniteConstantPairedProgram
import SecondFiniteProjectedData

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 180000

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

variable {D E K : Type} [CommRing D] [IsDomain D] [CommRing E] [Field K]

/-- The inner variable is the displacement p. The outer variable is
the second scale a. The base cancellation is imposed before specialization. -/
theorem paired_polynomial_jet (ρ : D →+* E) (a p : D)
    (ha : a≠0) (hp : p≠0) (hρ : ρ a=0) (hπ : ρ p=0)
    (f : (D[X])[X]) (j : ℕ) (hf : (X^j:(D[X])[X])∣f)
    (h₀ : (f.eval (C a)).eval 0=0) (h₁ : (f.eval (C a)).eval p=0) :
    finiteScaleJet ρ (f.coeff j)=0 := by
  obtain ⟨g,rfl⟩ := hf
  rw [eval_mul,eval_pow,eval_X,eval_mul,eval_pow,eval_C] at h₀ h₁
  have hg₀ := (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ ha)
  have hg₁ := (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ ha)
  let h := g.eval (C a)
  have h₀' : h.coeff 0=0 := by rw [coeff_zero_eq_eval_zero];exact hg₀
  have h₁' : ρ (h.coeff 1)=0 := by
    apply secondFinite_scalePolynomial_filtered_residue ρ p hp hπ h 1 _ hg₁
    intro d hd
    rw [show d=0 by omega];exact h₀'
  have hh : finiteScaleJet ρ h=0 := by
    apply TrivSqZeroExt.ext
    · change ρ (h.coeff 0)=0
      rw [h₀',map_zero]
    exact h₁'
  have hA : finiteScaleJet ρ (C a)=0 := by
    apply TrivSqZeroExt.ext
    · change ρ ((C a).coeff 0)=0
      rw [coeff_C_zero,hρ]
    change ρ ((C a).coeff 1)=0
    rw [coeff_C,ite_eq_right (by decide : (1:ℕ)≠0),map_zero]
  have hQ : (g.map (finiteScaleJet ρ)).eval (finiteScaleJet ρ (C a))=0 := by
    rw [eval_map_apply];exact hh
  rw [hA,←coeff_zero_eq_eval_zero,coeff_map] at hQ
  have he : (X^j*g).coeff j=g.coeff 0 := by
    simpa only [Nat.zero_add] using coeff_X_pow_mul g j 0
  rw [he];exact hQ

def pairEval (ι : D →+* K) (a p : D) (b : K) :
    DualNumber ((D[X])[X]) →+* DualNumber K :=
  finiteDualScaleMap (eval₂RingHom (ι.comp (evalRingHom p)) (ι a)) b

omit [IsDomain D] in
theorem pairEval_zero (ι : D →+* K) (hi : Function.Injective ι) (a p : D)
    (b : K) (hb : b≠0) (z : DualNumber ((D[X])[X])) (hz : pairEval ι a p b z=0) :
    (z.fst.eval (C a)).eval p=0 ∧ (z.snd.eval (C a)).eval p=0 := by
  let φ := ι.comp (evalRingHom p)
  have hφ : φ (C a)=ι a := by
    change ι ((C a).eval p)=ι a
    rw [eval_C]
  have aux (f : (D[X])[X]) (h : f.eval₂ φ (ι a)=0) : (f.eval (C a)).eval p=0 := by
    rw [←hφ,eval₂_at_apply] at h
    exact hi (h.trans (map_zero ι).symm)
  have h₀ := congrArg TrivSqZeroExt.fst hz
  have h₁ := congrArg TrivSqZeroExt.snd hz
  change b*z.snd.eval₂ φ (ι a)=0 at h₁
  exact ⟨aux _ h₀,aux _ ((mul_eq_zero.mp h₁).resolve_left hb)⟩

theorem pairEval_jet (ι : D →+* K) (hi : Function.Injective ι)
    (ρ : D →+* E) (a p : D) (b : K)
    (ha : a≠0) (hp : p≠0) (hb : b≠0) (hρ : ρ a=0) (hπ : ρ p=0)
    (j : ℕ) (z : DualNumber ((D[X])[X])) (hz : finiteScaleColor j z)
    (h₀ : pairEval ι a 0 b z=0) (h₁ : pairEval ι a p b z=0) :
    finiteScalePick j (finiteDualScaleMap (finiteScaleJet (finiteScaleJet ρ)) (1:DualNumber (DualNumber E)) z)=0 := by
  obtain ⟨h₀f,h₀s⟩ := pairEval_zero ι hi a 0 b hb z h₀
  obtain ⟨h₁f,h₁s⟩ := pairEval_zero ι hi a p b hb z h₁
  have h := paired_polynomial_jet ρ a p ha hp hρ hπ
  have hj : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases hj with hj|hj|hj|hj
  · rw [finiteScalePick,hj]
    exact h z.fst 0 (by simp) h₀f h₁f
  · rw [finiteScalePick,hj]
    change (1*finiteScaleJet (finiteScaleJet ρ) z.snd).fst=0
    rw [one_mul];exact h z.snd 0 (by simp) h₀s h₁s
  · rw [finiteScalePick,hj]
    simp only [finiteScaleColor,hj] at hz
    exact h z.fst 1 (by rw [pow_one];exact hz.2) h₀f h₁f
  rw [finiteScalePick,hj]
  simp only [finiteScaleColor,hj] at hz
  change (1*finiteScaleJet (finiteScaleJet ρ) z.snd).snd=0
  rw [one_mul];exact h z.snd 1 (by rw [pow_one];exact hz.2) h₀s h₁s

#print axioms paired_polynomial_jet
#print axioms pairEval
#print axioms pairEval_zero
#print axioms pairEval_jet
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

variable {R : Type} [CommRing R] [Nontrivial R] [Algebra ℚ R]

theorem paired_grade (g : Grade R) (rat0 : ∀ q : ℚ, g.pure 0 (algebraMap ℚ R q))
    {Y : R[X]} (hy : Centered Y 32) (hY : g.Good Y) (w : RowInput R) (δ : R)
    (ha : g.pure 10 w.a) (hb : g.pure 9 w.b) (hd : g.pure 8 w.d)
    (hf : g.pure 6 w.f) (hg : g.pure 5 w.g)
    (hx : g.pure 0 w.x) (ht : g.pure 0 w.t) (hu : g.pure 0 w.u)
    (hs : g.pure 2 w.s) (hr : g.pure 1 w.r) (hδ : g.pure 0 δ) :
    g.Good (finiteConstantPaired Y w δ) := by
  let z := {w with c:=0}
  let z₀ := {z with x:=0}
  let T₀ := sectionT Y z₀
  let e := z.x*hOf Y T₀
  have hT₀ : g.Good T₀ := finite_high_section_zero_good g rat0 hy hY z₀ ha hb hd hf hg rfl
  obtain ⟨hV₀,_,hW₀,_⟩ := finite_high_graded_div g hy (section_center Y z₀) hY hT₀
  have hH : g.pure 3 (hOf Y T₀) := by
    have h2 : g.pure 0 (2:R) := by
      rw [←map_ofNat (algebraMap ℚ R) 2];exact rat0 _
    rw [hOf,sub_eq_add_neg,sub_eq_add_neg]
    exact g.add (g.add (g.add (hV₀ 3)
      (g.neg (g.period (by decide) (g.mul (hV₀ 6) (hW₀ 1)))))
      (g.neg (g.period (by decide) (g.mul (hV₀ 5) (hW₀ 2)))))
      (g.mul (g.mul h2 (hW₀ 2)) (hW₀ 1))
  have he : g.pure 3 e := g.mul hx hH
  have hL := finiteConstantProgram_good g rat0 hy hY z e δ ha hb hd hf hg he ht hs hr hδ
  have hT := finite_high_section_eta_good g rat0 hy hY z ha hb hd hf hg he
  obtain ⟨hV,_,hW,_⟩ := finite_high_graded_div g hy (section_center Y z) hY hT
  have hD : g.Good (secD Y z) :=
    g.good_add (g.good_add (g.good_add (g.good_add hT (g.good_mul (g.constant ht) hW))
      (g.mono hs)) (by simpa only [pow_one] using g.mono hr)) (g.constant (g.zero 0))
  have hU : g.Good (wbar (secV Y z) (secW Y z)) := by
    have h2 : g.pure 2 ((secV Y z).coeff 6-(secW Y z).coeff 2) := by
      rw [sub_eq_add_neg];exact g.add (g.period (by decide) (hV 6)) (g.neg (hW 2))
    have h1 : g.pure 1 ((secV Y z).coeff 5-(secW Y z).coeff 1) := by
      rw [sub_eq_add_neg];exact g.add (g.period (by decide) (hV 5)) (g.neg (hW 1))
    exact g.good_add (g.good_add (g.high (by decide)) (g.mono h2))
      (by simpa only [pow_one] using g.mono h1)
  have hC : g.Good (secC Y z) := g.good_sub hV
    (g.good_add (g.good_mul (g.constant hx) hU) (g.constant hu))
  have hd' := secD_center hy z
  have hc' := secC_center hy z
  have hQ : g.Good (secQuot Y z) := (g.good_div_mod Y _ hY hD hd'.monic (by rw [hd'.degree])).1
  have hS : g.Good (secS Y z) := (g.good_div_mod _ _ hQ hC hc'.monic (by rw [hc'.degree])).2
  exact g.good_add hL hS

#print axioms paired_grade
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

variable {R S D E K : Type} [CommRing R] [CommRing S] [CommRing D] [CommRing E] [Field K]

def pairedLine (w : RowInput R) (p x u : R) : RowInput R :=
  {w with x:=p*x, u:=2*w.t+p*u, c:=0, s:=p*w.s, r:=p*w.r}

theorem pairedLine_map (φ : R →+* S) (w : RowInput R) (p x u : R) :
    mapRowInput φ (pairedLine w p x u)=pairedLine (mapRowInput φ w) (φ p) (φ x) (φ u) := by
  apply rowInput_ext <;> simp [mapRowInput,pairedLine,map_ofNat]

def linearLift (u : Fin 10→D) (x d : D) : RowInput (DualNumber ((D[X])[X])) :=
  pairedLine (finiteLowRowMonomial (C ∘ u)) (finiteScaleMonomial 0 (X:D[X]))
    (finiteScaleMonomial 0 (C x)) (finiteScaleMonomial 0 (C d))

def linearTarget (y : Fin 31→D) :=
  NormalB.target (fun j => finiteScaleMonomial j.val (C (y j)))

def linearStep (h : D) := finiteScaleMonomial 0 (X:D[X])*finiteScaleMonomial 0 (C h)

theorem pairEval_constant (ι : D →+* K) (a p : D) (b : K) (j : ℕ) (y : D) :
    pairEval ι a p b (finiteScaleMonomial j (C y))=
      finiteDualScaleMap (eval₂RingHom ι (ι a)) b (finiteScaleMonomial j y) := by
  let φ := ι.comp (evalRingHom p)
  have hc : φ (C y)=ι y := by
    change ι ((C y).eval p)=ι y
    rw [eval_C]
  have hj : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  rcases hj with hj|hj|hj|hj
  · simp only [finiteScaleMonomial,hj]
    change (⟨(C (C y)).eval₂ φ (ι a),b*(0:(D[X])[X]).eval₂ φ (ι a)⟩:DualNumber K)=
      ⟨(C y).eval₂ ι (ι a),b*(0:D[X]).eval₂ ι (ι a)⟩
    rw [eval₂_C,eval₂_C,hc,eval₂_zero,eval₂_zero]
  · simp only [finiteScaleMonomial,hj]
    change (⟨(0:(D[X])[X]).eval₂ φ (ι a),b*(C (C y)).eval₂ φ (ι a)⟩:DualNumber K)=
      ⟨(0:D[X]).eval₂ ι (ι a),b*(C y).eval₂ ι (ι a)⟩
    rw [eval₂_C,eval₂_C,hc,eval₂_zero,eval₂_zero]
  · simp only [finiteScaleMonomial,hj]
    change (⟨(C (C y)*X).eval₂ φ (ι a),b*(0:(D[X])[X]).eval₂ φ (ι a)⟩:DualNumber K)=
      ⟨(C y*X).eval₂ ι (ι a),b*(0:D[X]).eval₂ ι (ι a)⟩
    rw [eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,eval₂_X,eval₂_X,hc,eval₂_zero,eval₂_zero]
  simp only [finiteScaleMonomial,hj]
  change (⟨(0:(D[X])[X]).eval₂ φ (ι a),b*(C (C y)*X).eval₂ φ (ι a)⟩:DualNumber K)=
    ⟨(0:D[X]).eval₂ ι (ι a),b*(C y*X).eval₂ ι (ι a)⟩
  rw [eval₂_mul,eval₂_mul,eval₂_C,eval₂_C,eval₂_X,eval₂_X,hc,eval₂_zero,eval₂_zero]

def jetBase (x : K) : DualNumber K := ⟨x,0⟩

theorem pairEval_zero_color (ι : D →+* K) (a p : D) (b : K) (f : D[X]) :
    pairEval ι a p b (finiteScaleMonomial 0 f)=jetBase (ι (f.eval p)) := by
  let φ := ι.comp (evalRingHom p)
  change (⟨(C f).eval₂ φ (ι a),b*(0:(D[X])[X]).eval₂ φ (ι a)⟩:DualNumber K)=⟨φ f,0⟩
  rw [eval₂_C,eval₂_zero,mul_zero]

theorem pairEval_physical (ι : D →+* K) (a p : D) (b : K) (x d h : D)
    (Y : (DualNumber K)[X]) (w : RowInput (DualNumber K))
    (y : Fin 31→D) (u : Fin 10→D)
    (hy : (NormalB.target (fun j => finiteScaleMonomial j.val (y j))).map
      (finiteDualScaleMap (eval₂RingHom ι (ι a)) b)=Y)
    (hu : ∀ j, finiteDualScaleMap (eval₂RingHom ι (ι a)) b
      (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues w 0 j) :
    let φ := pairEval ι a p b
    (linearTarget y).map φ=Y ∧
    mapRowInput φ (linearLift u x d)=pairedLine w (jetBase (ι p)) (jetBase (ι x)) (jetBase (ι d)) ∧
    φ (linearStep h)=jetBase (ι p)*jetBase (ι h) := by
  let φ := pairEval ι a p b
  dsimp only
  have hU := finiteLowRow_actual_map φ w 0 (C ∘ u)
    (fun j => (pairEval_constant ι a p b _ _).trans (hu j))
  refine ⟨?_,?_,?_⟩
  · have he := NormalB.target_map φ (fun j => finiteScaleMonomial j.val (C (y j)))
    have he' := NormalB.target_map (finiteDualScaleMap (eval₂RingHom ι (ι a)) b)
      (fun j => finiteScaleMonomial j.val (y j))
    exact he.trans ((congrArg NormalB.target (funext (fun j =>
      pairEval_constant ι a p b j.val (y j)))).trans (he'.symm.trans hy))
  · rw [linearLift,pairedLine_map,hU,pairEval_zero_color,pairEval_zero_color,pairEval_zero_color,
      eval_X,eval_C,eval_C]
    rfl
  rw [linearStep,map_mul,pairEval_zero_color,pairEval_zero_color,eval_X,eval_C]

#print axioms pairedLine
#print axioms pairedLine_map
#print axioms linearLift
#print axioms linearTarget
#print axioms linearStep
#print axioms pairEval_constant
#print axioms jetBase
#print axioms pairEval_zero_color
#print axioms pairEval_physical
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000

variable {D E K : Type} [CommRing D] [CommRing E] [Field K]

abbrev dualStepRing (R : Type) [CommRing R] : CommRing (DualNumber R) := inferInstance

local instance (R : Type) [CommRing R] : CommRing (DualNumber (DualNumber (DualNumber R))) :=
  dualStepRing (DualNumber (DualNumber R))

local instance (R : Type) [CommRing R] [Algebra ℚ R] : Algebra ℚ (DualNumber R) :=
  secondDualRatAlgebra R

def frozen (ρ : D →+* E) : D → DualNumber E := fun x => finiteScaleJet ρ (C x)
def epsilonLine (ρ : D →+* E) := finiteJetMonomial 0 (finiteScaleJet ρ X)

theorem linearLift_residue (ρ : D →+* E) (y : Fin 31→D) (u : Fin 10→D)
    (x d h : D) :
    let ψ := finiteDualScaleMap (finiteScaleJet (finiteScaleJet ρ)) (1:DualNumber (DualNumber E))
    let ε := epsilonLine ρ
    let m := fun t => finiteJetMonomial 0 (frozen ρ t)
    (linearTarget y).map ψ=NormalB.target (fun j => finiteJetMonomial j.val (frozen ρ (y j))) ∧
    mapRowInput ψ (linearLift u x d)=pairedLine (finiteLowRowJet (frozen ρ ∘ u)) ε (m x) (m d) ∧
    ψ (linearStep h)=ε*m h := by
  refine ⟨finiteScaleTarget_jet (finiteScaleJet ρ) (C ∘ y),?_,?_⟩
  · dsimp only
    rw [linearLift,pairedLine_map,finiteLowRow_jet,finiteScaleMonomial_jet,
      finiteScaleMonomial_jet,finiteScaleMonomial_jet]
    rfl
  dsimp only
  rw [linearStep,map_mul,finiteScaleMonomial_jet,finiteScaleMonomial_jet]
  rfl

variable [IsDomain D] [Algebra ℚ D] [Algebra ℚ E] [Algebra ℚ K]

theorem linearLift_good (y : Fin 31→D) (u : Fin 10→D) (x d h : D) :
    (finiteScaleGrade (D:=D[X])).Good
      (finiteConstantPaired (linearTarget y) (linearLift u x d) (linearStep h)) := by
  let g := finiteScaleGrade (D:=D[X])
  let p := finiteScaleMonomial 0 (X:D[X])
  have rat (c : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber ((D[X])[X])) c) := ⟨rfl,trivial⟩
  have h2 : g.pure 0 2 := by
    rw [←map_ofNat (algebraMap ℚ (DualNumber ((D[X])[X]))) 2]
    exact rat _
  have hp : g.pure 0 p := finiteScaleMonomial_good 0 X
  have hu : ∀ j : Fin 10, g.pure (finiteLowFieldColor j)
      (finiteScaleMonomial (finiteLowFieldColor j) (C (u j))) :=
    fun j => finiteScaleMonomial_good _ _
  have h0 (r : D) : g.pure 0 (finiteScaleMonomial 0 (C r)) := finiteScaleMonomial_good 0 (C r)
  refine paired_grade g rat (NormalB.target_top _) (finiteScaleTarget_good (C ∘ y))
    (linearLift u x d) (linearStep h) (hu 0) (hu 1) (hu 2) (hu 3) (hu 4) ?_ (hu 5) ?_ ?_ ?_ ?_
  · exact g.mul hp (h0 x)
  · exact g.add (g.mul h2 (hu 5)) (g.mul hp (h0 d))
  · exact g.mul hp (hu 7)
  · exact g.mul hp (hu 8)
  exact g.mul hp (h0 h)

theorem paired_jet_zero (ι : D →+* K) (hi : Function.Injective ι)
    (ρ : D →+* E) (a p : D) (b : K)
    (ha : a≠0) (hp : p≠0) (hb : b≠0) (hρ : ρ a=0) (hπ : ρ p=0)
    (x d h : D) (Y : (DualNumber K)[X]) (w : RowInput (DualNumber K))
    (y : Fin 31→D) (u : Fin 10→D)
    (hY : Centered Y 32)
    (hy : (NormalB.target (fun j => finiteScaleMonomial j.val (y j))).map
      (finiteDualScaleMap (eval₂RingHom ι (ι a)) b)=Y)
    (hu : ∀ j, finiteDualScaleMap (eval₂RingHom ι (ι a)) b
      (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues w 0 j)
    (j : ℕ) (hj : 4<j ∨ j=3)
    (he : (finiteConstantPaired Y (pairedLine w (jetBase (ι p)) (jetBase (ι x)) (jetBase (ι d)))
      (jetBase (ι p)*jetBase (ι h))).coeff j=0) :
    let ε := epsilonLine ρ
    let m := fun t => finiteJetMonomial 0 (frozen ρ t)
    let Y' := NormalB.target (fun j => finiteJetMonomial j.val (frozen ρ (y j)))
    let w' := pairedLine (finiteLowRowJet (frozen ρ ∘ u)) ε (m x) (m d)
    finiteScalePick j ((finiteConstantPaired Y' w' (ε*m h)).coeff j)=0 := by
  let P := finiteConstantPaired (linearTarget y) (linearLift u x d) (linearStep h)
  let ψ := finiteDualScaleMap (finiteScaleJet (finiteScaleJet ρ)) (1:DualNumber (DualNumber E))
  have hT : Centered (linearTarget y) 32 := NormalB.target_top _
  have map (s : D) :
      pairEval ι a s b (P.coeff j)=(finiteConstantPaired Y
        (pairedLine w (jetBase (ι s)) (jetBase (ι x)) (jetBase (ι d)))
        (jetBase (ι s)*jetBase (ι h))).coeff j := by
    obtain ⟨hy',hu',hh'⟩ := pairEval_physical ι a s b x d h Y w y u hy hu
    rw [←coeff_map]
    unfold P
    rw [finiteConstantPaired_map _ hT,hy',hu',hh']
  have h₀ : pairEval ι a 0 b (P.coeff j)=0 := by
    rw [map 0,map_zero,show jetBase (0:K)=0 from rfl,zero_mul]
    apply finiteConstantPaired_base hY _ _ _ _ _ j hj <;> simp [pairedLine]
  have h₁ := (map p).trans he
  have hres : finiteScalePick j (ψ (P.coeff j))=0 :=
    pairEval_jet ι hi ρ a p b ha hp hb hρ hπ j (P.coeff j)
      (linearLift_good y u x d h j) h₀ h₁
  obtain ⟨hy',hu',hh'⟩ := linearLift_residue ρ y u x d h
  rw [←coeff_map] at hres
  unfold P at hres
  rw [finiteConstantPaired_map ψ hT,hy',hu',hh'] at hres
  exact hres

#print axioms dualStepRing
#print axioms frozen
#print axioms epsilonLine
#print axioms linearLift_residue
#print axioms linearLift_good
#print axioms paired_jet_zero
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
