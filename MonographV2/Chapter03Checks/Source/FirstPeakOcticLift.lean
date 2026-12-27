import FirstPeakOcticHead

/-! The two odd observations vanish at zero amplitude. Their exact first derivatives identify the nonzero deficit in the fifth projection. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Octic
open Tenth Direction Dilation PencilTwist
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

def family (y : Fin 31 → R) (w : RowInput R) (p o : R) :=
  input (trial (NormalB.target (labels y o)) (vary w o) (o*p))

theorem family_map [Nontrivial R] (φ : R →ₐ[ℚ] S) (y : Fin 31 → R) (w : RowInput R)
    (p o : R) :
    φ ∘ family y w p o=family (φ ∘ y) (mapInput φ w) (φ p) (φ o) := by
  funext i
  rw [Function.comp_apply,family,family,←labels_map,←vary_map,←map_mul,
    ←trial_map φ (NormalB.target_top _)]
  let a := trial (NormalB.target (labels y o)) (vary w o) (o*p)
  let f := φ.toRingHom
  have ht : Centered a.T 12 := prefix_top _ _ _
  have e : pOf (a.transport f).Y (a.transport f).T=(pOf a.Y a.T).map f :=
    (actual_p_map f ht).symm
  change f (input a i)=input (a.transport f) i
  simp only [input,e,Division.v f ht,coeff_map,map_sub,map_mul,apply_ite f]

def polynomial (y : Fin 31 → R) (w : RowInput R) (p : R) :=
  family (C ∘ y) (mapInput (rat C) w) (C p) X

theorem map_polynomial [Nontrivial R] (φ : R[X] →+* S) (ψ : R →+* S)
    (h : ∀ t, φ (C t)=ψ t) (y : Fin 31 → R) (w : RowInput R)
    (p : R) (i : Bool) :
    φ (polynomial y w p i)=family (ψ ∘ y) (mapInput (rat ψ) w)
      (ψ p) (φ X) i := by
  let f := rat φ
  have d : mapInput f (mapInput (rat C) w)=mapInput (rat ψ) w := by
    simp only [mapInput,f,rat,AlgHom.coe_mk,h]
  have r : f ∘ (C ∘ y)=ψ ∘ y := funext fun j => h (y j)
  have s (n : R) : f (C n)=ψ n := h n
  have j := family_map f (C ∘ y) (mapInput (rat C) w) (C p) X
  simp only [s,r,d] at j
  exact congrFun j i


variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}

theorem zero (y : Fin 31 → K) (w : RowInput K) (p : K) (i : Bool) :
    family y w p 0 i=0 := by
  let Y := NormalB.target (labels y 0)
  let a := vary w 0
  let D := trial Y a 0
  have n : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  have hy : Centered Y 32 := NormalB.target_top _
  have ey : scale (-1) 32 Y=Y := by unfold Y;rw [opposite_target,neg_zero]
  have et : scale (-1) 12 D.T=D.T := by
    have k := section_prefix n hy a 0
    rw [ey,show scaledInputs (-1) a=a by norm_num [scaledInputs,a,vary],mul_zero] at k
    exact k.symm
  have t : Centered D.T 12 := prefix_top _ _ _
  obtain ⟨j,k⟩ := big (Y:=Y) n t
  rw [ey,et] at j k
  have v : D.V=scale (-1) 8 D.V := j
  have b : pOf D.Y D.T=scale (-1) 20 (pOf D.Y D.T) := k
  have odd {P : K[X]} {n i : ℕ} (h : P=scale (-1) n P) (a : i≤n) (s : (-1:K)^(n-i)= -1) :
      P.coeff i=0 := by
    have q := congrArg (fun p : K[X] => p.coeff i) h
    rw [exact_slot (neg_ne_zero.mpr one_ne_zero) n i a,s] at q
    linear_combination q/2
  rw [family,zero_mul]
  change input D i=0
  cases i
  · exact odd b (by decide : 7≤20) (by norm_num)
  change (pOf D.Y D.T).coeff 5-(pOf D.Y D.T).coeff 8*D.V.coeff 5=0
  rw [odd b (by decide : 5≤20) (by norm_num),odd v (by decide : 5≤8) (by norm_num),
    mul_zero,sub_zero]

variable [CharZero (ResidueField A)]
local instance : Algebra ℚ (DualNumber (ResidueField A)) := secondDualRatAlgebra _
theorem differentiate [Algebra ℚ A] (y : Fin 31 → A) (w : RowInput A) (p z : A)
    (nz : z≠0) (hz : A.valuation z<1) (i : Bool) (x : ResidueField A)
    (e : family (toDual A ∘ y) (mapInput (rat (toDual A)) w) (toDual A p)
      (line _) i=line _*embed _ x) :
    reads A (family (A.subtype ∘ y) (mapInput (rat A.subtype) w) (p:K) (z:K) i/(z:K)) x := by
  let F := polynomial y w p i
  let Y := A.subtype ∘ y
  let v := mapInput (rat A.subtype) w
  have up (t : A) : A.subtype (F.eval t)=family Y v (p:K) (t:K) i := by
    let f := A.subtype.comp (evalRingHom t)
    have h := map_polynomial f A.subtype (fun _ => congrArg A.subtype eval_C) y w p i
    rw [show f X=(t:K) from congrArg A.subtype eval_X] at h
    exact h
  have h0 : F.eval 0=0 := by
    apply A.subtype_injective
    rw [up,map_zero]
    exact zero _ _ _ _
  have q : residue A z=0 := by rw [residue_eq_zero_iff,A.valuation_lt_one_iff];exact hz
  obtain ⟨b,f,k⟩ := odd_divide F z q h0
  unfold F at k
  unfold line at e
  rw [map_polynomial (jet (residue A)) (toDual A) (jet_const _),Direction.jet_X,e] at k
  have a : residue A b=x := by
    apply sub_eq_zero.mp
    apply detect
    rw [map_sub,mul_sub,sub_eq_zero]
    exact k.symm
  have nonzero : A.subtype z≠0 := (map_ne_zero_iff _ A.subtype_injective).mpr nz
  change reads A (family Y v (p:K) (z:K) i/A.subtype z) x
  rw [←up,f,_root_.map_mul,mul_div_cancel_left₀ _ nonzero,←a]
  exact read_scalar b

variable [Algebra PencilField K] {Y : K[X]} {w : RowInput K} {o : K}
theorem probe (m : Active A Y w o) (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (ha : A.valuation w.a<1) (hd : w.d=1) (hf : A.valuation w.f<1)
    (hg : A.valuation w.g<A.valuation o)
    (hb : red A (Y.coeff 29/o)=3*red A (w.b/o)) :
    let T := sectionT Y w
    let P := pOf Y T
    let V := vOf Y T
    reads A (P.coeff 7/o) 0 ∧
    reads A ((P.coeff 5-P.coeff 8*V.coeff 5)/o) (5*red A (w.b/o)) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  let q := pointed A w o
  let σ := red A (Y.coeff 29/o)
  let x := red A (entry Y w/o)
  obtain ⟨_,b,g,p⟩ := sizes m
  let z := liftTo A o m.small.le
  let u := liftTo A (entry Y w/o) p
  let v : RowInput A :=
    ⟨liftTo A w.a h.a,liftTo A _ b,liftTo A w.d h.d,liftTo A w.f h.f,
      liftTo A _ g,0,0,0,0,0,0⟩
  have up : vary (mapInput (rat A.subtype) v) (z:K)=stub w 0 0 0 0 := by
    change (⟨w.a,o*(w.b/o),w.d,w.f,o*(w.g/o),0,A.subtype 0,0,A.subtype 0,
      A.subtype 0,o*A.subtype 0⟩ : RowInput K)=_
    rw [mul_div_cancel₀ _ m.nz,mul_div_cancel₀ _ m.nz,map_zero,mul_zero]
    rfl
  have un : z≠0 := fun k => m.nz (congrArg (fun t : A => (t:K)) k)
  let j := embed (ResidueField A)
  let l := line (ResidueField A)
  have dd (k : K) (r : A.valuation k≤1) : toDual A (liftTo A k r)=j (red A k) :=
    congrArg j (red_of (liftTo A k r)).symm
  have down : vary (mapInput (rat (toDual A)) v) l=Head.raw (headWord q.a σ q.b q.d q.f q.g x) := by
    change (⟨toDual A (liftTo A w.a h.a),l*toDual A (liftTo A _ b),
      toDual A (liftTo A w.d h.d),toDual A (liftTo A w.f h.f),
      l*toDual A (liftTo A _ g),0,toDual A 0,0,toDual A 0,toDual A 0,
      l*toDual A 0⟩ : RowInput (DualNumber (ResidueField A)))=_
    simp only [dd,map_zero,mul_zero]
    rfl
  have y : toDual A ∘ lifted h m=single (j σ) := by
    have e : toDual A ∘ lifted h m=j ∘ single σ := by
      change _=j ∘ single (red A (Y.coeff 29/o))
      rw [←lifted_down m h]
      rfl
    rw [e]
    funext i
    by_cases eq29 : i.val=29 <;> simp [single,eq29]
  have xp : x=0 := (reads.of_lt (show A.valuation (entry Y w/o)<1 by
    rw [map_div₀,div_lt_one₀ (A.valuation.pos_iff.mpr m.nz)];exact ((pivot m h hc).2.1 ha).1)).2
  have za : q.a=0 := (reads.of_lt ha).2
  have zd : q.d=1 := by change red A w.d=1;rw [hd,red_one]
  have zf : q.f=0 := (reads.of_lt hf).2
  have zg : q.g=0 := (reads.of_lt (show A.valuation (w.g/o)<1 by
    rw [map_div₀,div_lt_one₀ (A.valuation.pos_iff.mpr m.nz)];exact hg)).2
  let c := headWord q.a σ q.b q.d q.f q.g x
  have tx : c 1=3*c 2 := by change j σ=3*j q.b;rw [show σ=3*q.b from hb,map_mul,map_ofNat]
  obtain ⟨h7,h5⟩ := values c (show c 0^(1+1)=0 from nil)
    (by change j q.a=0;rw [za,map_zero]) tx (by change j q.d=1;rw [zd,map_one])
    (by change j x=0;rw [xp,map_zero]) (by change j q.f=0;rw [zf,map_zero])
    (by change j q.g=0;rw [zg,map_zero])
  let goal (i : Bool) : ResidueField A := if i then 5*q.b else 0
  have e (i : Bool) : family (toDual A ∘ lifted h m) (mapInput (rat (toDual A)) v)
      (toDual A u) l i=l*j (goal i) := by
    rw [family,y,square_label,down,show toDual A u=j x from dd _ p]
    cases i
    · rw [show goal false=0 from rfl,map_zero,mul_zero]
      exact h7
    rw [show goal true=5*q.b from rfl,map_mul j (5 : ResidueField A) q.b,map_ofNat]
    exact h5.trans (by change 5*l*j q.b=l*(5*j q.b);ring)
  have take (i : Bool) := differentiate (lifted h m) v u z un m.small i _ (e i)
  have value (i : Bool) :
      reads A (input (trial Y (stub w 0 0 0 0) (entry Y w)) i/o) (goal i) := by
    have out := take i
    rw [family,show NormalB.target (labels (A.subtype ∘ lifted h m) (z:K))=Y from
      lifted_up m h,up,show (z:K)*(u:K)=entry Y w from mul_div_cancel₀ _ m.nz] at out
    exact out
  have r := value false
  have t := value true
  rw [trial,original_prefix h.center] at r t
  exact ⟨r,t⟩

#print axioms zero
#print axioms differentiate
#print axioms probe
end Octic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
