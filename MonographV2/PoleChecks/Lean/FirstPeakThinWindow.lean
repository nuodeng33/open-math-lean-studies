import FirstPeakThinRecover
import FirstPeakTenthTallEnd
import FirstPeakTenthQuarticSixth
import FirstPoleWideMixedB

/-! A nonzero independent combination of two original target labels detects equality at the physical scale. Consequently every small configuration is impossible. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64 PolarLayer.Weighted
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 72000
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare Tail IsLocalRing Source
open FiniteLayer
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {ρ : K} {Y : K[X]} {w : RowInput K}

omit [CharZero K] in
theorem label_form [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation) :
    8*red A (FiniteLayer.label K 27)-7*red A (FiniteLayer.label K 30)≠0 := by
  let y : Fin 31 → ResidueField A := fun i => red A (constants K i)
  have a : AlgebraicIndependent ℚ y := residual_labels hc
  have even : red A (FiniteLayer.label K 30)=y 30 := rfl
  have odd : red A (FiniteLayer.label K 27)*y 29=y 27 := by
    have k : FiniteLayer.label K 27*constants K 29=constants K 27 := by
      rw [FiniteLayer.label,ite_eq_right (by decide),div_mul_cancel₀ _
        (A.valuation.ne_zero_iff.mp ((unit_coeff hc 29).trans_ne one_ne_zero))]
    change _ * red A (constants K 29)=red A (constants K 27)
    rw [←red_mul (label_bound hc _).le (unit_coeff hc _).le,k]
  let p : MvPolynomial (Fin 31) ℚ := 8*MvPolynomial.X 27-7*MvPolynomial.X 30*MvPolynomial.X 29
  have nz : p≠0 := by
    intro e
    have h := congrArg (MvPolynomial.aeval (fun i : Fin 31 => if i=27 then (1:ℚ) else 0)) e
    norm_num [p] at h
  have inj : Function.Injective
      (MvPolynomial.aeval y : MvPolynomial (Fin 31) ℚ →ₐ[ℚ] ResidueField A) := a
  intro m
  apply (map_ne_zero_iff _ inj).mpr nz
  simp only [p,map_mul,map_sub,map_ofNat,MvPolynomial.aeval_X]
  rw [even] at m
  linear_combination y 29*m-8*odd

omit [CharZero K] in
theorem observe [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation)
    (x : Fin 8 → A) (y : Fin 31 → A)
    (hy : ∀ i, A.subtype (y i)=(A.subtype (x 5))^FiniteLayer.weight i.val*FiniteLayer.label K i)
    (j t n : A) (highest : ∃ i : Fin 8, i.val<6 ∧ residue A (x i)≠0) :
    Visible (residue A ∘ pack x j t n y) := by
  let ψ := residue A
  have w (i : Fin 31) (h : FiniteLayer.weight i.val=2) :
      ψ (y i)=(ψ (x 5))^2*red A (FiniteLayer.label K i) := by
    have e : red A (A.subtype (y i))=ψ (y i) := red_of (y i)
    have k : (A.subtype (x 5))^2=A.subtype (x 5^2) := (map_pow _ _ _).symm
    have r : A.valuation (A.subtype (x 5^2))≤1 := A.valuation_le_one (x 5^2)
    have j : red A (A.subtype (x 5^2))=ψ (x 5^2) := red_of (x 5^2)
    rw [←e,hy,h,k,red_mul r (label_bound hc i).le,j,map_pow]
  change ψ (x 0)≠0 ∨ ψ (x 1)≠0 ∨ ψ (x 2)≠0 ∨ ψ (x 3)≠0 ∨ ψ (x 4)≠0 ∨
    8*ψ (y 27)-7*ψ (y 30)≠0
  by_contra! h
  obtain ⟨a,b,c,d,e,f⟩ := h
  rw [w 27 (by decide),w 30 (by decide)] at f
  obtain ⟨i,hi,ne⟩ := highest
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ne a
  · exact ne b
  · exact ne c
  · exact ne d
  · exact ne e
  apply mul_ne_zero (pow_ne_zero 2 ne) (label_form hc)
  change ψ (x 5)^2*(8*red A (FiniteLayer.label K 27)-7*red A (FiniteLayer.label K 30))=0
  linear_combination f

theorem small_excluded [IsAlgClosed K] (hc : CenteredAtZero A.valuation)
    (h : Small A ρ Y w) : False := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let _ : CharZero (ResidueField A) := residual_charZero hc
  obtain ⟨u,v,m,x,r⟩ := Thin.select (reduction A) (coordinates ρ Y w) h.vanish h.scale
  obtain ⟨j,n,y,hj,hn,hy⟩ := code_exists hc h r
  let t := liftTo A w.d h.model.d
  let c := pack x j t n y
  let a := liftTo A u r.up.le
  have vl : A.valuation v≤1 := by
    have z := r.vp
    split at z
    · rw [z,map_one]
    exact z.le
  let b := liftTo A v vl
  have inv : A.subtype j≠0 := right_ne_zero_of_mul (hj.trans_ne (target29 hc h).1)
  let ψ := rat (residue A)
  let ι := rat A.subtype
  have e : ψ a=0 := (reduction A).kernel a |>.mp r.up
  have f : Place ψ (!m) b := by
    have q := r.vp
    unfold Place
    cases m
    · change residue A b=0
      exact ((reduction A).kernel b).mp q
    change residue A b=1
    have one : b=1 := Subtype.ext (show v=1 from q)
    rw [one,map_one]
  apply no_solution (x:=c) (m:=m) (t:=u*v*w.x)
  refine ⟨rfl,rfl,observe hc x y hy j t n r.highest,r.large,?_⟩
  intro z0
  have g : ι ∘ launch a b (replace c z0)=words u v x j t n z0 y := by
    funext i
    simp only [Function.comp_apply,launch,advance,map_mul,map_pow]
    rfl
  have l := actual_link hc h r hj hn hy z0 t (show A.subtype t=w.d from rfl)
  refine response a b (replace c z0) ψ m e f rfl ι w.x r.un r.vn inv ?_
  rw [g]
  exact Calc.both h.model l

#print axioms label_form
#print axioms observe
#print axioms small_excluded
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support

/-! If a sixth unit has a quartic pole, the true fifth remainder must attain the odd scale. All smaller odd fifth coefficients are excluded without specializing the odd place. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64 PolarLayer.Weighted
noncomputable section
set_option maxHeartbeats 58000000
set_option maxRecDepth 72000
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare Tail IsLocalRing Source
open Tenth
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {o : K}

structure Narrow (A : ValuationSubring K) (Y : K[X]) (w : RowInput K) (o : K) : Prop where
  model : Model A.valuation Y w
  active : Active A Y w o
  unit : w.f=1
  tn : w.t≠0
  sn : w.s≠0
  z : A.valuation w.t⁻¹<1
  x : A.valuation (w.t⁻¹*w.s)<1
  q : A.valuation ((w.t⁻¹)^2*w.c)<1
  r : A.valuation (w.t⁻¹*w.r)<A.valuation o
  k : A.valuation (3*Y.coeff 30-8*w.a)<1
  l : A.valuation (3*Y.coeff 29-8*w.b)<A.valuation o
  p : A.valuation (entry Y w)<A.valuation o
  scale : A.valuation o=max (A.valuation (Y.coeff 29)) (A.valuation w.g)
  product : reads A (2*((w.t⁻¹)^2*w.c)*w.s) 1

theorem window (m : Active A Y w o) (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (a : A.valuation w.a<1) (b : A.valuation w.b<1)
    (f : w.f=1) (g : A.valuation w.g<1) (t : 1<A.valuation w.t) : Narrow A Y w o := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let z := w.t⁻¹
  have l := Tall.no_larger m h hc a f t
  have u := Wide.lens_of (w:=w) t le_rfl (max_le_iff.mp l).1 (max_le_iff.mp l).2
  have vf : v w.f=1 := by rw [f,map_one]
  obtain ⟨q,x,_⟩ := Wide.sixth_thin h hc a b vf t u
  obtain ⟨r,l0,e⟩ := Rescaled.sixth_direction m h hc a b f t l
  have p := (pivot m h hc).2.1 a
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have eight : v 8=1 := by simpa using hc.integer_unit 8 (by decide)
  have k : v (3*Y.coeff 30-8*w.a)<1 :=
    v.map_sub_lt (by rw [map_mul,three,one_mul];exact h.small ⟨30,by decide⟩)
      (by rw [map_mul,eight,one_mul];exact a)
  have c := (Wide.sixth_pairs h hc a b vf g t u).1
  rw [f,red_one] at c
  have product : reads A (2*(z^2*w.c)*w.s) 1 := by
    rw [show 2*(z^2*w.c)*w.s=2*(z*w.c)*(z*w.s) by ring]
    exact c
  have sn : w.s≠0 := by
    intro n
    rw [n,mul_zero] at product
    exact zero_ne_one ((red_zero A).symm.trans product.2)
  exact ⟨h,m,f,v.pos_iff.mp (zero_lt_one.trans t),sn,u.small,x,q,r,k,l0,p.1,e,product⟩

variable (hc : CenteredAtZero A.valuation) (h : Narrow A Y w o)
include hc h
theorem ninth_error :
    A.valuation (2*((w.t⁻¹)^2*w.c)*w.r-w.g)<A.valuation o := by
  let z := w.t⁻¹
  let X := z*w.s
  let D := z*w.r
  let q := z^2*w.c
  let v := A.valuation
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let P := pOf Y T
  let E := Quartic.e9 T V W P (Y%ₘT) z X D
  have g := graded h.active h.model hc
  have e : v E≤v o := (g.upper_errors h.active.small.le h.z.le h.x.le h.r.le).2.2
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have u : 0=z*E-w.g+2*q*w.r-q*V.coeff 6*P.coeff 11-W.coeff 1*X^2+2*V.coeff 6*X*D := by
    have m := ((top h.model).normalized (inv_mul_cancel₀ h.tn)).2.2
    rw [(sectionT_ok h.model.center w).L5] at m
    exact m
  have sm {b a : K} (l : v b<1) (r : v a≤v o) : v (b*a)<v o := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left r zero_le).trans_lt
      ((mul_lt_mul_of_pos_right l (v.pos_iff.mpr h.active.nz)).trans_eq (one_mul _))
  have a : v (q*V.coeff 6*P.coeff 11)<v o :=
    sm (Six.small_times _ h.q (g.v0 6).1) h.p.le
  have b : v (W.coeff 1*X^2)<v o := by
    rw [mul_comm,sq]
    exact sm (Six.small_times _ h.x h.x.le) ((g.w 1).2 (by decide))
  have c : v (2*V.coeff 6*X*D)<v o := by
    rw [mul_comm (2*V.coeff 6) X]
    exact sm (Six.small_times _ h.x (Six.times_bounded _ two.le (g.v0 6).1)) h.r.le
  rw [show 2*((w.t⁻¹)^2*w.c)*w.r-w.g =
      q*V.coeff 6*P.coeff 11+W.coeff 1*X^2-2*V.coeff 6*X*D-z*E by
        change 2*q*w.r-w.g=_
        linear_combination -u]
  exact v.map_sub_lt (v.map_sub_lt (v.map_add_lt a b) c) (sm h.z e)

theorem linear_small (g : A.valuation w.g<A.valuation o) :
    A.valuation (w.r/(w.s*o))<1 := by
  let v := A.valuation
  have e := unit_read h.product one_ne_zero
  have p := v.map_add_lt (ninth_error hc h) g
  rw [sub_add_cancel] at p
  have m := mul_lt_mul_of_pos_left p (v.pos_iff.mpr h.sn)
  rw [←map_mul,show w.s*(2*((w.t⁻¹)^2*w.c)*w.r)=2*((w.t⁻¹)^2*w.c)*w.s*w.r by ring,
    map_mul,e,one_mul] at m
  rw [map_div₀,div_lt_one₀ (v.pos_iff.mpr (mul_ne_zero h.sn h.active.nz)),map_mul]
  exact m

theorem fifth_unit [IsAlgClosed K] {ρ : K} (nr : ρ≠0) (sr : A.valuation ρ<1)
    (labels : ∀ i : Fin 31, Y.coeff i.val=ρ^(32-i.val)*GeometricMass.target K dst₁ i) :
    A.valuation w.g=A.valuation o := by
  let v := A.valuation
  let z := w.t⁻¹
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have g0 : v w.g≤v o := by rw [h.scale];exact le_max_right _ _
  apply g0.eq_of_not_lt
  intro g
  have q : v o=v (Y.coeff 29) := by
    have e := h.scale
    rcases le_total (v w.g) (v (Y.coeff 29)) with l|l
    · exact e.trans (max_eq_left l)
    exact False.elim (g.ne (e.trans (max_eq_right l)).symm)
  have y : 0<v (Y.coeff 29) := (v.pos_iff.mpr h.active.nz).trans_eq q
  have scale : v z=v (z*w.s)*v (z^2*w.c) := by
    have m := unit_read h.product one_ne_zero
    have p : v (z^2*w.c)*v w.s=1 := by
      rw [map_mul,map_mul,two,one_mul] at m
      exact m
    rw [map_mul,mul_assoc,mul_comm (v w.s),p,mul_one]
  have strict {x : K} (e : v x<v o) : v (x/Y.coeff 29)<1 := by
    rw [map_div₀,div_lt_one₀ y,←q]
    exact e
  apply small_excluded hc (ρ:=ρ) (Y:=Y) (w:=w)
  refine ⟨h.model,labels,nr,h.unit,h.tn,h.sn,scale,?_⟩
  intro i
  fin_cases i
  · exact h.x
  · exact h.q
  · exact h.k
  · exact strict h.l
  · exact strict h.p
  · exact sr
  · exact strict g
  have t := linear_small hc h g
  rw [map_div₀,map_mul,q] at t
  change v (w.r/(w.s*Y.coeff 29))<1
  rwa [map_div₀,map_mul]

#print axioms window
#print axioms ninth_error
#print axioms linear_small
#print axioms fifth_unit
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Support
