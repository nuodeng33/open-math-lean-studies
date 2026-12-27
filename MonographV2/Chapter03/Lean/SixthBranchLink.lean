import SixthBranchPolynomial
import SixthBranchFinal

/-! A common algebraic interface for the two directions. A chart
identity is tested at arbitrary field-valued coordinates with nonzero
denominators. It need not mention series roots or assume their existence. -/
namespace MF25.ReflectionSixthPacket.Lift.Poly
open Chart RatJet RatJet.Sixth RatJet.Sixth.Solution Reduction MultiplicationBudget
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
variable {K E R κ Γ : Type} [Field K] [CharZero K] [Field E] [CharZero E]
    [CommRing R] [Field κ] [CharZero κ] [LinearOrderedCommGroupWithZero Γ]

structure Pair (K : Type) [Field K] [CharZero K] where
  b : ℕ → K
  independent : AlgebraicIndependent ℚ (b ∘ pos)
  outer : Block K
  inner : Block K
  outerInitial : Starts outer First.table b
  innerInitial : Starts inner Deep.table b
  v : K
  hv : v≠0

namespace Pair
variable (s : Pair K) (ι : K⟦X⟧ →+* E) (y : AffineB.Labels E)

def curves : Charts K :=
  ⟨s.b,s.independent,expand s.outer,expand s.inner,s.outerInitial.formal,s.innerInitial.formal⟩

def packet := s.curves.packet s.v s.hv 0

def down (w : Fin 11 → ℕ) (x : Column E) (Z : E) (u : Column E) :=
  ∀ j, x j=Z^(w j)*u j

/-- Both true for the same polynomial coefficients at all admissible
arguments. The sixth quotient coefficient is read separately. -/
structure Identifies (s : Pair K) (ι : K⟦X⟧ →+* E) (y : AffineB.Labels E) : Prop where
  y30 : y 30=ι (PowerSeries.C (s.b 10))
  outer : ∀ Z a, Z≠0 → a.e≠0 → a.w≠0 → Rel (s.packet.direction ι) Z a →
    ∀ u, down firstWeight (rawVector a) Z u →
    (Constant.normalizedEleven (NormalB.target y) (s.packet.direction ι) Z a ↔
      ∀ j, atPoint s.outer (ι.comp PowerSeries.C) u Z j=0)
  inner : ∀ Z a, Z≠0 → a.e≠0 → a.w≠0 → Rel (s.packet.direction ι) Z a →
    ∀ u, down secondWeight (translate (y 30) Z (rawVector a)) Z u →
    (Constant.normalizedEleven (NormalB.target y) (s.packet.direction ι) Z a ↔
      ∀ j, atPoint s.inner (ι.comp PowerSeries.C) u Z j=0)

open PowerSeries

def pull (z : K⟦X⟧) (hz : constantCoeff z=0) :=
  ι.comp (substAlgHom (R:=K) (HasSubst.of_constantCoeff_zero' hz)).toRingHom

omit [CharZero K] [CharZero E] in
theorem pull_apply (z : K⟦X⟧) (hz : constantCoeff z=0) (r : K⟦X⟧) :
    pull ι z hz r=ι (r.subst z) := by
  let hs : HasSubst z := HasSubst.of_constantCoeff_zero' hz
  change ι (substAlgHom (R:=K) hs r)=_
  rw [coe_substAlgHom]

omit [CharZero K] [CharZero E] in
theorem pull_C (z : K⟦X⟧) (hz : constantCoeff z=0) (t : K) :
    pull ι z hz (C t) = ι (C t) := by
  rw [pull_apply,subst_C,←PowerSeries.C_apply]

omit [CharZero K] [CharZero E] in
theorem pull_X (z : K⟦X⟧) (hz : constantCoeff z=0) : pull ι z hz X=ι z := by
  rw [pull_apply,subst_X (HasSubst.of_constantCoeff_zero' hz)]

omit [CharZero K] [CharZero E] in
theorem specialize {p : Block K} {u : Column K⟦X⟧} (hu : solved (expand p) u)
    (z : K⟦X⟧) (hz : constantCoeff z=0) :
    ∀ j, atPoint p (ι.comp C) (pull ι z hz ∘ u) (ι z) j=0 := by
  intro j
  have h := congrArg (pull ι z hz) (hu j)
  have c : (pull ι z hz).comp C = ι.comp C := by
    ext t
    exact pull_C ι z hz t
  rw [expand_eval,atPoint_map,c,pull_X,map_zero] at h
  exact h

omit [CharZero E] in
theorem down_first (i : Fin 4) (h : i.val<2) (z : K⟦X⟧) (hz : constantCoeff z=0) :
    down firstWeight (rawVector (s.packet.coordinates ι i z)) (ι z)
      (pull ι z hz ∘ s.curves.curve i) := by
  let σ := pull ι z hz
  have e : σ X=ι z := pull_X ι z hz
  let x := s.curves.normalized 0 i
  let t : K⟦X⟧ → E := fun a => ι (a.subst z)
  have te : t=⇑σ := funext fun a => (pull_apply ι z hz a).symm
  change down firstWeight ![t x.a,t x.b,t x.d,t x.s,t x.V,t x.e,t x.t,t x.p,t x.c,t x.r,t x.w]
    (ι z) (σ ∘ s.curves.curve i)
  rw [te]
  intro j
  fin_cases j <;> simp [x,firstWeight,Charts.normalized,Charts.shift,Charts.ePower,wOrder,h,e]

omit [CharZero E] in
theorem down_second (i : Fin 4) (h : ¬i.val<2) (z : K⟦X⟧) (hz : constantCoeff z=0)
    (hy : y 30=ι (C (s.b 10))) :
    down secondWeight (translate (y 30) (ι z) (rawVector (s.packet.coordinates ι i z))) (ι z)
      (pull ι z hz ∘ s.curves.curve i) := by
  let σ := pull ι z hz
  have e : σ X=ι z := pull_X ι z hz
  let x := s.curves.normalized 0 i
  let t : K⟦X⟧ → E := fun a => ι (a.subst z)
  have te : t=⇑σ := funext fun a => (pull_apply ι z hz a).symm
  let g := ι.comp C
  have p : σ (C (3*s.curves.b 10/8))=3*y 30/8 := by
    rw [hy]
    refine (pull_C ι z hz _).trans ?_
    change g (3*s.b 10/8)=3*g (s.b 10)/8
    rw [map_div₀,map_mul,map_ofNat,map_ofNat]
  have q : σ (C (s.curves.b 10/16))=y 30/16 := by
    rw [hy]
    refine (pull_C ι z hz _).trans ?_
    change g (s.b 10/16)=g (s.b 10)/16
    rw [map_div₀,map_ofNat]
  change down secondWeight (translate (y 30) (ι z)
    ![t x.a,t x.b,t x.d,t x.s,t x.V,t x.e,t x.t,t x.p,t x.c,t x.r,t x.w])
    (ι z) (σ ∘ s.curves.curve i)
  rw [te]
  intro j
  fin_cases j <;> simp [x,secondWeight,translate,Charts.normalized,Charts.shift,Charts.ePower,wOrder,h,e,p,q]
  all_goals ring

theorem forward [IsAlgClosed K] (hi : Function.Injective ι) (h : s.Identifies ι y) :
    s.packet.ReadsRows ι y := by
  intro r
  let z := r.2.val
  have hz : constantCoeff z=0 := r.2.property.1
  have hn := s.packet.point_nonzero r
  have nz := Branches.mapped_ne ι hi hn
  have he := Branches.coordinate_ne ι hi hz hn (s.packet.eOrder r.1)
  have hw := Branches.coordinate_ne ι hi hz hn (s.packet.side_order r.1)
  have rel := (s.packet.same_parameter ι hi _ _ hz hn).mpr r.2.property.2
  by_cases hr : r.1.val<2
  · exact (h.outer _ _ nz he hw rel _ (s.down_first ι _ hr z hz)).mpr
      (specialize ι (s.curves.first_curves r.1 hr).1 z hz)
  · exact (h.inner _ _ nz he hw rel _ (s.down_second ι y _ hr z hz h.y30)).mpr
      (specialize ι (s.curves.deep_curves r.1 (by omega)) z hz)

#print axioms specialize
#print axioms down_first
#print axioms down_second
#print axioms forward
end Pair

section Local
open MvPolynomial
variable (p : Block K) (g : K →+* R) (f : R →+* κ) (δ : R) (k : ℕ) (t : K)

def system : System R := fill (head p g δ) (X 11^k*X 10^2*X 4-C ((g t)^2))

theorem system_face {D : Data} {b : ℕ → K} (h : Starts p D b)
    (hd : f δ=0) (hk : 0<k) (ht : t≠0) :
    Face f (system p g δ k t) D (f.comp g ∘ b) k (f (g t)) := by
  refine ⟨?_,?_,hk,?_⟩
  · intro i
    rw [system,fill,Fin.lastCases_castSucc,head_zero p g f δ hd i,h i,initial_map]
  · change MvPolynomial.map f (X 11^k*X 10^2*X 4-C ((g t)^2) : MvPolynomial (Fin 12) R)=_
    simp
  · exact (map_ne_zero (f.comp g)).mpr ht

theorem read_residue {D : Data} {b : ℕ → K} (h : Starts p D b)
    (hd : f δ=0) {x : Column R} (eq : ∀ j, atPoint p g x δ j=0) :
    D.rows (pack (f.comp g ∘ b) (f ∘ x)) := by
  intro j
  have e := congrArg f (eq j)
  rw [atPoint_map,hd,map_zero] at e
  have r := congrArg (eval₂Hom (f.comp g) (f ∘ x)) (h j)
  rw [initial_eval] at r
  change evalR 42 (pack ((f.comp g) ∘ b) (f ∘ x)) (D.row j)=0
  rw [←r]
  unfold atZero
  rw [atPoint_map]
  have c : (eval₂Hom (f.comp g) (f ∘ x)).comp C = f.comp g := by
    ext i
    simp
  have v : (eval₂Hom (f.comp g) (f ∘ x)) ∘ X=f ∘ x := funext fun _ => eval₂Hom_X' _ _ _
  rw [c,v,map_zero]
  exact e

omit [CharZero K] in
theorem joins {x : Column R} {c : R} (eq : ∀ j, atPoint p g x (δ*c) j=0)
    (r : c^k*x 10^2*x 4=(g t)^2) :
    ∀ j, eval (addUnit x c) (system p g δ k t j)=0 := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change eval (addUnit x c) (X 11^k*X 10^2*X 4-C ((g t)^2))=0
    rw [map_sub,map_mul,map_mul,map_pow,map_pow,eval_C,eval_X,eval_X,eval_X]
    exact sub_eq_zero.mpr r
  · rw [system,fill,Fin.lastCases_castSucc]
    exact (head_eval p g δ x c i).trans (eq i)

omit [CharZero K] [CharZero E] in
theorem eval_back {φ : R →+* E} (inj : Function.Injective φ)
    {γ : K →+* E} (comm : φ.comp g=γ) {x : Column R} {z : R}
    (eq : ∀ j, atPoint p γ (φ ∘ x) (φ z) j=0) :
    ∀ j, atPoint p g x z j=0 := by
  intro j
  apply inj
  rw [atPoint_map,comm,map_zero,eq]

end Local

open PowerSeries
namespace Pair

variable (s : Pair K) (ι : K⟦X⟧ →+* E) (ν : Valuation E Γ)
    (y : AffineB.Labels E) (φ : R →+* E) (f : R →+* κ) (g : K →+* R)

structure Place (ι : K⟦X⟧ →+* E) (ν : Valuation E Γ)
    (φ : R →+* E) (f : R →+* κ) (g : K →+* R) : Prop where
  reduction : Reduction ν φ f
  constant : φ.comp g = ι.comp C
  small : Branches.PositivePlace ι ν

variable {ι ν φ f g}

omit [CharZero K] [CharZero E] [CharZero κ] in
theorem Place.outer_tiny (v : Place ι ν φ f g) :
    ∃ r : R, φ r=ι (X^10) ∧ f r=0 := by
  have h := v.small (X^10) (by simp)
  obtain ⟨r,hr⟩ := v.reduction.lifts _ h.le
  exact ⟨r,hr,(v.reduction.kernel r).mp (by rw [hr];exact h)⟩

omit [CharZero K] [CharZero E] [CharZero κ] in
theorem Place.inner_tiny (v : Place ι ν φ f g) :
    ∃ r : R, φ r=ι (X^2) ∧ f r=0 := by
  have h := v.small (X^2) (by simp)
  obtain ⟨r,hr⟩ := v.reduction.lifts _ h.le
  exact ⟨r,hr,(v.reduction.kernel r).mp (by rw [hr];exact h)⟩

theorem independent_image (s : Pair K) (r : K →+* κ) :
    AlgebraicIndependent ℚ ((r ∘ s.b) ∘ pos) := by
  let a : K →ₐ[ℚ] κ := {r with commutes' := r.map_rat_algebraMap}
  exact s.independent.map' (f:=a) a.injective

omit [CharZero E] in
theorem Place.extract (v : Place ι ν φ f g) {z : E} (hz : ν z<1)
    {p : Block K} {D : Data} {b : ℕ → K} (first : Starts p D b)
    {x : Column R} (solved : ∀ i, atPoint p (ι.comp C) (φ ∘ x) z i=0) :
    D.rows (pack (f.comp g ∘ b) (f ∘ x)) := by
  obtain ⟨r,hr⟩ := v.reduction.lifts _ hz.le
  have fr : f r=0 := (v.reduction.kernel r).mp (by rw [hr];exact hz)
  apply read_residue p g f r first fr
  apply eval_back p g v.reduction.injective v.constant
  rw [hr]
  exact solved

omit [CharZero E] [CharZero κ] in
theorem Place.assemble (v : Place ι ν φ f g)
    {p : Block K} {x : Column R} {Z : E} {δ : R} {k : ℕ} {n : ℕ}
    (positive : 0<k) (balance : k+3=2*n+4)
    (root : (φ δ)^k*(φ (g s.v))^2=(s.packet.direction ι)^2)
    (nz : Z≠0) (nd : φ δ≠0)
    (rel : (s.packet.direction ι)^2*Z^3=(Z^n*φ (x 10))^2*(Z^4*φ (x 4)))
    (solved : ∀ i, atPoint p (ι.comp C) (φ ∘ x) Z i=0)
    (hw : f (x 10)≠0) (hV : f (x 4)≠0) :
    ∃ c : R, φ c=Z/φ δ ∧ ∀ j,
      MvPolynomial.eval (addUnit x c) (system p g δ k s.v j)=0 := by
  have r := unit_relation nz nd k n balance root rel
  have b : f (g s.v)≠0 := (map_ne_zero (f.comp g)).mpr s.hv
  obtain ⟨c,hc,_⟩ := unit_lift v.reduction positive (v.reduction.value_one b)
    (v.reduction.value_one hw) (v.reduction.value_one hV) r
  refine ⟨c,hc,joins p g δ k s.v ?_ ?_⟩
  · apply eval_back p g v.reduction.injective v.constant
    rw [map_mul,hc,mul_div_cancel₀ _ nd]
    exact solved
  · apply v.reduction.injective
    rw [map_mul,map_mul,map_pow,map_pow,map_pow,hc]
    exact r

variable [Algebra ℚ R]

/-- Two improper scales remain to test. Neither requires representing
unknown points by series. The proper-scale residue equations follow
from the chart polynomials themselves. -/
structure Limits (s : Pair K) (ι : K⟦X⟧ →+* E) (ν : Valuation E Γ)
    (y : AffineB.Labels E) (φ : R →+* E) (f : R →+* κ) (g : K →+* R) : Prop where
  outer : ∀ Z a, Z≠0 → a.e≠0 → a.w≠0 → Rel (s.packet.direction ι) Z a →
    Constant.normalizedEleven (NormalB.target y) (s.packet.direction ι) Z a →
    ∀ t, ν Z<ν t → ν t<1 → ∀ u, Represents φ firstWeight (rawVector a) t u →
      First.table.rows (pack 0 (f ∘ u))
  edge : ∀ Z a, Z≠0 → a.e≠0 → a.w≠0 → Rel (s.packet.direction ι) Z a →
    Constant.normalizedEleven (NormalB.target y) (s.packet.direction ι) Z a →
    ∀ u, Represents φ firstWeight (rawVector a) Z u → f (u 10)=0 →
      ∀ t, ν (Z^3)<ν t → ν t<1 → ∀ z,
        Represents φ extraWeight (φ ∘ shifted (g (s.b 10)) u) t z →
        Boundary.intermediate (pack (f.comp g ∘ s.b) (augment (f ∘ u) (f ∘ z)))

theorem original_rows {h Z : E} {a : Normal E} (hz : Z≠0) (he : a.e≠0)
    (eq : Genuine (NormalB.target y) (recover h Z a)) :
    Constant.normalizedEleven (NormalB.target y) h Z a := by
  have hn : Z^2*a.e*(recover h Z a).alpha=1 := mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ hz) he)
  exact ((Constant.original_iff (NormalB.target_top y) (recover h Z a)
    (inv_ne_zero (pow_ne_zero _ hz)) hn).mp eq).1

omit [CharZero E] in
theorem small_vector {Z : E} {a : Normal E} (h : center ν Z a) :
    ∀ j, ν (rawVector a j)<1 := by
  obtain ⟨_,ha,hb,hd,hs,hV,he,ht,hp,hc,hr,hw⟩ := h
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact hd
  · exact hs
  · exact hV
  · exact he
  · exact ht
  · exact hp
  · exact hc
  · exact hr
  · exact hw

theorem reverse [IsAlgClosed E] (hi : Function.Injective ι) (v : Place ι ν φ f g)
    (id : s.Identifies ι y) (limits : s.Limits ι ν y φ f g)
    {δ η : R} (hδ : φ δ=ι (X^10)) (hη : φ η=ι (X^2)) :
    s.packet.InCharts ι ν y φ (system s.outer g δ 3 s.v) (system s.inner g η 15 s.v) := by
  rintro ⟨⟨Z,a⟩,hz,he,hw,rel,_,_,_,_,hc,hg⟩
  have orig := original_rows y hz he hg
  let b := f.comp g ∘ s.b
  have hb : AlgebraicIndependent ℚ (b ∘ pos) := s.independent_image (f.comp g)
  have outer (u : Column R) (hu : Represents φ firstWeight (rawVector a) Z u) :=
    (id.outer Z a hz he hw rel (φ ∘ u) hu).mp orig
  have atFirst (u : Column R) (hu : Represents φ firstWeight (rawVector a) Z u) :
      First.table.rows (pack b (f ∘ u)) :=
    v.extract hc.1 s.outerInitial (outer u hu)
  have test : FaceTests ν φ f b (g (s.b 10)) (rawVector a) Z :=
    ⟨rfl,limits.outer Z a hz he hw rel orig,atFirst,limits.edge Z a hz he hw rel orig⟩
  have cv : φ (g s.v)=ι (C s.v) := DFunLike.congr_fun v.constant _
  rcases scale_alternatives v.reduction hb hz (small_vector hc) test with ⟨u,hu,h10⟩|⟨u,hu⟩
  · left
    have h4 := (first_ready b hb _ (atFirst u hu) h10).2.1
    have root : (φ δ)^3*φ (g s.v)^2=(s.packet.direction ι)^2 := by
      change _ = (ι (X^15)*ι (C s.v))^2
      rw [hδ,cv,map_pow,map_pow]
      ring
    have nd : φ δ≠0 := hδ.trans_ne (Branches.mapped_ne ι hi (pow_ne_zero _ X_ne_zero))
    have e : a.w=Z^1*φ (u 10) := hu 10
    have w : a.V=Z^4*φ (u 4) := hu 4
    have r : (s.packet.direction ι)^2*Z^3=(Z^1*φ (u 10))^2*(Z^4*φ (u 4)) := by
      rw [←e,←w]
      exact rel
    obtain ⟨c,hc',ok⟩ := v.assemble s (by decide : 0<3) (n:=1) (by decide) root hz nd r
      (outer u hu) h10 h4
    rw [hδ] at hc'
    exact ⟨⟨addUnit u c,ok⟩,scaled_first (y:=y 30) hz hu hc'⟩
  · right
    have hy : φ (g (s.b 10))=y 30 := (DFunLike.congr_fun v.constant _).trans id.y30.symm
    rw [hy] at hu
    have inner := (id.inner Z a hz he hw rel (φ ∘ u) hu).mp orig
    obtain ⟨_,h10,h4,_⟩ := deep_ready b hb (f ∘ u) (v.extract hc.1 s.innerInitial inner)
    have root : (φ η)^15*φ (g s.v)^2=(s.packet.direction ι)^2 := by
      change _ = (ι (X^15)*ι (C s.v))^2
      rw [hη,cv,map_pow,map_pow]
      ring
    have nd : φ η≠0 := hη.trans_ne (Branches.mapped_ne ι hi (pow_ne_zero _ X_ne_zero))
    have e : a.w=Z^7*φ (u 10) := hu 10
    have w : a.V=Z^4*φ (u 4) := hu 4
    have r : (s.packet.direction ι)^2*Z^3=(Z^7*φ (u 10))^2*(Z^4*φ (u 4)) := by
      rw [←e,←w]
      exact rel
    obtain ⟨c,hc',ok⟩ := v.assemble s (by decide : 0<15) (n:=7) (by decide) root hz nd r
      inner h10 h4
    rw [hη] at hc'
    exact ⟨⟨addUnit u c,ok⟩,scaled_deep hz hu hc'⟩

variable [IsAlgClosed K] [IsAlgClosed E] [IsAlgClosed κ]

theorem exhaustive (hi : Function.Injective ι) (v : Place ι ν φ f g)
    (id : s.Identifies ι y) (limits : s.Limits ι ν y φ f g) :
    Function.Bijective (s.packet.decodedPoint ι ν y hi v.small
      (Branches.centered_packet s.curves _ s.hv 0) (s.forward ι y hi id)) := by
  obtain ⟨δ,hδ,fδ⟩ := v.outer_tiny
  obtain ⟨η,hη,fη⟩ := v.inner_tiny
  exact s.packet.chart_exhaustion ι ν y hi φ (s.reverse y hi v id limits hδ hη)
    v.reduction.reflect (s.independent_image (f.comp g))
    (system_face s.outer g f δ 3 s.v s.outerInitial fδ (by decide) s.hv)
    (system_face s.inner g f η 15 s.v s.innerInitial fη (by decide) s.hv)
    v.small (Branches.centered_packet s.curves _ s.hv 0) (s.forward ι y hi id)

theorem ordered (hi : Function.Injective ι) (v : Place ι ν φ f g)
    (id : s.Identifies ι y) (limits : s.Limits ι ν y φ f g)
    (F : Polynomial E) (hf : F.coeff 32≠0) (hy : AlgebraicIndependent ℚ y)
    (he : NormalB.normalized F=NormalB.target y) (h29 : y 29=s.packet.direction ι) :
    Nat.card (s.packet.Points ι ν y)=36 ∧ Nat.card (OrderedCenter ν (y 29) F hf y hy he)=12 := by
  obtain ⟨δ,hδ,fδ⟩ := v.outer_tiny
  obtain ⟨η,hη,fη⟩ := v.inner_tiny
  exact s.packet.ordered_from_charts ι ν y hi φ (s.reverse y hi v id limits hδ hη)
    v.reduction.reflect (s.independent_image (f.comp g))
    (system_face s.outer g f δ 3 s.v s.outerInitial fδ (by decide) s.hv)
    (system_face s.inner g f η 15 s.v s.innerInitial fη (by decide) s.hv)
    v.small (Branches.centered_packet s.curves _ s.hv 0) (s.forward ι y hi id) F hf hy he h29

#print axioms Place.extract
#print axioms Place.assemble
#print axioms reverse
#print axioms exhaustive
#print axioms ordered
end Pair
end
end MF25.ReflectionSixthPacket.Lift.Poly
