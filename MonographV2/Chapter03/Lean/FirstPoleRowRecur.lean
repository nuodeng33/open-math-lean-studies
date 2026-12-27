import FirstPoleRead
import FirstPoleUnitScale

/-! Divide the exact remainder by its unbounded shift. Its constant
term drops out of the normalized residue. All odd slots retain
division by the pencil parameter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 20000

variable {K : Type} [Field K] {A : ValuationSubring K}

theorem leading_row {τ s a b z : K} {i : ℕ} (hτ : τ≠0)
    (hs : 1 < A.valuation s)
    (ha : (parityGrade A.valuation (A.valuation τ)).pure i a)
    (hb : (parityGrade A.valuation (A.valuation τ)).pure i b)
    (hz : (parityGrade A.valuation (A.valuation τ)).pure i z)
    (eq : a+s*b-s*z=0) :
    layer A τ i b=layer A τ i z := by
  have h : A.valuation (s*((b-z)/τ^(i%2))) ≤ 1 := by
    rw [←mul_div_assoc,show s*(b-z)= -a by linear_combination eq,neg_div,Valuation.map_neg]
    exact rescale_le hτ ha
  rw [layer,layer,(red_congr (rescale_le hτ hb) (rescale_le hτ hz)),←sub_div]
  exact tiny_factor zero_lt_one hs h

theorem leading_square {τ s a b p w : K} {i : ℕ} (hi : i ≠ 0)
    (hτ : τ≠0) (ht : A.valuation τ<1) (hs : 1 < A.valuation s)
    (ha : (parityGrade A.valuation (A.valuation τ)).pure i a)
    (hb : (parityGrade A.valuation (A.valuation τ)).pure i b)
    (hp : (parityGrade A.valuation (A.valuation τ)).pure i (s*p))
    (hw : A.valuation (s*w) ≤ A.valuation τ)
    {V : K[X]} (hv : (parityGrade A.valuation (A.valuation τ)).Good V)
    (eq : 0=a+s*b+s^2*(-p-w*V.coeff (i-1))) :
    layer A τ i b =
      layer A τ i (s*p) +
      if i%2=1 then red A (s*w/τ)*view A τ V (i-1) else 0 := by
  let g := parityGrade A.valuation (A.valuation τ)
  have hW : g.pure 1 (s*w) := ⟨hw.trans ht.le,fun _ => hw⟩
  have ix : 1+(i-1)=i := by omega
  have hc : g.pure i (s*w*V.coeff (i-1)) := by
    have h := g.mul hW (hv (i-1))
    rw [ix] at h
    exact h
  have hbc : layer A τ i (s*w*V.coeff (i-1)) =
      if i%2=1 then red A (s*w/τ)*view A τ V (i-1) else 0 := by
    have h := layer_mul hτ ht hW (hv (i-1))
    rw [ix,layer_odd _ _ (by decide : (1:ℕ)%2=1)] at h
    rw [h,view]
    split_ifs <;> first | rfl | omega
  rw [←hbc,←layer_add hτ hp hc]
  apply leading_row hτ hs ha hb (g.add hp hc)
  linear_combination -eq

variable [CharZero K]

def slopeTrace (A : ValuationSubring K) (τ : K) (Y : K[X]) (w : RowInput K) :=
  let T := sectionT Y w
  red A (w.s*(wOf Y T).coeff 1/τ)

def reducedLinear (Y : K[X]) (w : RowInput K) :=
  let T := sectionT Y w
  let W := wOf Y T
  let h := W.coeff 2/2
  linearPart T (vOf Y T) W (lOf Y T) (pOf Y T) w.t (w.c-h*w.s) w.r h

variable [Algebra PencilField K]

theorem retained_row (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (h4 : A.valuation ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size A.valuation (origInput x.val).s (origInput x.val).r)
    (i : ℕ) (hi : 4 < i ∨ i=3) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    let e := (pOf Y T).coeff 11
    let τ := parameter K
    layer A τ i (cut V i (reducedLinear Y w)) =
      layer A τ i (w.s*((lOf Y T).coeff i-(if i=3 then e else 0))) +
        if i%2=1 then slopeTrace A τ Y w * view A τ V (i-1) else 0 := by
  let v := A.valuation
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let u := oddScale v x
  let h := W.coeff 2 / 2
  let d := w.c-h*w.s
  have hk : 2*h=W.coeff 2 := by unfold h;ring
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  have hV : Centered V 8 := v_top hy ok.cent
  have hW : Centered W 4 := w_top hy ok.cent
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  obtain ⟨hu,t0,v0,p0,w0,l0,o0⟩ := scaled_divisions hc x ht
  obtain ⟨hs,_,_,hd,_⟩ := displacements hc x ht h4 pole
  obtain ⟨hr,hw⟩ := scaled_displacements hc x ht h4 pole
  have half {z : K} (hz : v (2*z)≤1) : v z≤1 := by
    rwa [map_mul,two,one_mul] at hz
  have hh : v h≤1 := half (by rw [hk]; exact (w0 2).1)
  have hd' : v d≤1 := by
    apply half
    rw [show 2*d=2*w.c-W.coeff 2*w.s by unfold d;rw [←hk];ring]
    exact hd
  obtain ⟨a,b⟩ := bounded_parts v u T V W L P (Y%ₘT) w.t d w.r h
    t0 v0 w0 l0 p0 o0 hu h4 hd' hr hh
  have eq : cut V i (Y%ₘAffineB.twelfth x.val)=0 := cut_original x.val i hi
  change cut V i (AffineB.F x.val%ₘAffineB.twelfth x.val)=0 at eq
  rw [actual_split x.val h,cut_sub,cut_add,cut_add,cut_scale,cut_scale,cut_scale,
    cut_axis _ _ hi,mul_zero,sub_zero] at eq
  have aa := bounded_cut v u V _ i v0 a
  have bb := bounded_cut v u V _ i v0 b
  have pp := projected_size hc x ht h4 pole i hi
  have sc := oddScale_eq hc x ht h4 pole
  have hu' : u=v (parameter K) := sc
  rw [hu'] at aa bb
  rw [sc] at pp hw v0
  apply leading_square (by omega : i≠0) (parameter_ne K) hc.small hs aa bb pp hw v0
  have hcol := cut_square T V W L P w.t d w.r h hT hV hW hL hk i hi
  have e : cut V i (squarePart T V W P w.t d w.r h) =
      -(L.coeff i-(if i=3 then P.coeff 11 else 0))-W.coeff 1*V.coeff (i-1) := by
    rw [hcol]
    ring
  exact (congrArg (fun q => cut V i (constantPart T V W L P (Y%ₘT) w.t d w.r)+
    w.s*cut V i (linearPart T V W L P w.t d w.r h)+w.s^2*q) e.symm).trans eq |>.symm

#print axioms leading_square
#print axioms retained_row
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
