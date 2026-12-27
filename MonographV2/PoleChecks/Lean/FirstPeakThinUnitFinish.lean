import FirstPeakThinUnitLimit
import FirstPeakThinUnitPsi
import FirstPeakThinUnitExtract

/-! At the actual labels, a shrinking maximum exists among three coordinates. The low equations imply vanishing of the label obstruction after one division, enough to control the full high odd response. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source Tenth.Rescaled
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
open Dilation
namespace UnitPhase
open Support
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {ρ o M : K}
    (hc : CenteredAtZero A.valuation)
    (labels : ∀ i : Fin 31, Y.coeff i.val=ρ^(32-i.val)*GeometricMass.target K dst₁ i)
    (hr : A.valuation ρ<1) (h : Base A Y w o)

include h
omit [Algebra PencilField K] in
theorem displacement :
    reads A (w.r/(w.s*o)) (red A (w.g/o)) := by
  let z := w.t⁻¹
  let q := z^2*w.c
  have g : A.valuation (w.g/o)≤1 := by
    rw [map_div₀,div_le_one₀ (A.valuation.pos_iff.mpr h.nz),h.scale]
    exact le_max_right _ _
  have t : reads A ((2*q*w.r-w.g)/o) 0 := reads.of_lt (by
    rw [map_div₀,div_lt_one₀ (A.valuation.pos_iff.mpr h.nz)]
    exact h.ninth)
  apply unweight h.product
  have a := t.add (reads.of_le g)
  rw [zero_add] at a
  convert a using 1
  change 2*q*w.s*(w.r/(w.s*o))=_
  have sn := h.sn
  have on' := h.nz
  field_simp
  ring

include hc
include labels hr in
theorem answer (mn : M≠0) (sm : A.valuation M<1)
    (hk : A.valuation ((3*Y.coeff 30-8*w.a)/M)≤1)
    (hl : A.valuation ((3*Y.coeff 29-8*w.b)/o/M)≤1)
    (hh : reads A (hOf Y (sectionT Y w)/o/M) 0) :
    reads A ((2*Constant.J Y w+entry Y w)/o/M) 0 := by
  let k := 3*Y.coeff 30-8*w.a
  let l := 3*Y.coeff 29-8*w.b
  let H := hOf Y (sectionT Y w)
  let v := A.valuation
  have op := v.pos_iff.mpr h.nz
  have mp := v.pos_iff.mpr mn
  have k0 : v k≤v M := by rwa [map_div₀,div_le_one₀ mp] at hk
  have l0 : v l≤v o*v M := by
    rw [map_div₀,map_div₀,div_le_one₀ mp,div_le_iff₀ op,mul_comm (v M)] at hl
    exact hl
  have u : v H<v o*v M := by
    have d := (red_vanish hh.1).mp hh.2
    rw [map_div₀,map_div₀,div_lt_one₀ mp,div_lt_iff₀ op,mul_comm (v M)] at d
    exact d
  have le {a b : K} (s : v a≤1) (f : v b<v o*v M) : v (a*b)<v o*v M := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le s).trans_lt f
  obtain ⟨e,j⟩ := High.actual h.model.center w
  change 24*H=15*k*l+8*Y.coeff 27-7*Y.coeff 29*Y.coeff 30 at e
  have rel : obstruction Y=24*H-15*(k*l) := by rw [obstruction];linear_combination -e
  have yl : v (Y.coeff 29)≤v o := by rw [h.scale];exact le_max_left _ _
  have obs : v (obstruction Y)<v o*v M := by
    have xy : v (k*l)<v o*v M := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_left l0 zero_le).trans_lt
        (mul_lt_of_lt_one_left (mul_pos op mp) (k0.trans_lt sm))
    rw [rel]
    exact v.map_sub_lt (le (by simpa only [Nat.cast_ofNat] using (hc.integer_unit 24 (by decide)).le) u)
      (le (by simpa only [Nat.cast_ofNat] using (hc.integer_unit 15 (by decide)).le) xy)
  have e0 := psi_small hc labels hr h.size sm mn h.nz k0 l0 yl obs
  have v2 : v 2≤1 := by simpa only [Nat.cast_ofNat] using (hc.integer_unit 2 (by decide)).le
  have v3 : v 3≤1 := by simpa only [Nat.cast_ofNat] using (hc.integer_unit 3 (by decide)).le
  have r : 2*Constant.J Y w+entry Y w=2*(High.psiTerm Y k l-3*w.d*H) := by
    change Constant.J Y w+entry Y w/2+3*w.d*H=High.psiTerm Y k l at j
    linear_combination 2*j
  apply reads.of_lt
  rw [r,map_div₀,map_div₀,div_lt_one₀ mp,div_lt_iff₀ op,mul_comm (v M)]
  exact le v2 (v.map_sub_lt e0 (le (Six.times_bounded _ v3 h.model.d) u))

include labels hr in
theorem saturated [CharZero (ResidueField A)] (g : A.valuation w.g=A.valuation o)
    (e : Limits A Y w o) : False := by
  let v := A.valuation
  let z := w.t⁻¹
  let q := z^2*w.c
  let x := z*w.s
  let r := z*w.r
  let d := Thin.input Y w z
  let G := red A (w.g/o)
  have pv := v.pos_iff.mpr h.nz
  have vg : v (w.g/o)=1 := by rw [map_div₀,g,div_self pv.ne']
  have ng : G≠0 := fun e => ((red_vanish vg.le).mp e).ne vg
  have p0 : v (entry Y w/o)<1 := by rw [map_div₀,div_lt_one₀ pv];exact h.p
  obtain ⟨m,mn,sm,hx,hq,hp,nz⟩ :=
    visible A (mul_ne_zero (inv_ne_zero h.tn) h.sn) h.x h.q p0
  let X₀ := red A (x/m)
  let Q := red A (q/m)
  let P := red A (entry Y w/o/m)
  obtain ⟨a7,a11,h7,h11,eq⟩ := equations h
  have r' : reads A (r/o/m) (X₀*G) := by
    convert (reads.of_le hx).mul (displacement h) using 1
    change z*w.r/o/m=z*w.s/m*(w.r/(w.s*o))
    have sn := h.sn
    have on' := h.nz
    field_simp
  have z' : reads A (z/m/m) (2*X₀*Q) := by
    apply unweight h.product
    change reads A (2*q*w.s*(z/m/m)) _
    convert (reads.of_le hx).twice.mul (reads.of_le hq) using 1
    change 2*q*w.s*(z/m/m)=2*(z*w.s/m)*(q/m)
    ring
  have c : Chart A o m x r z q w.g (entry Y w) (Constant.J Y w) d.N
      (mix d z q) (beta d z q 5) (beta d z q 6) a7 a11 X₀ Q G P := by
    refine ⟨sm,reads.of_le hx,reads.of_le hq,reads.of_le hp,reads.of_le vg.le,
      r',z',e.n,e.j,e.three,e.five,e.six,?_,?_,nz⟩
    · rw [map_div₀,div_le_one₀ pv]
      exact h7
    have f := h11.add e.n
    rw [zero_add] at f
    convert f using 1
    ring
  obtain ⟨u,l,f⟩ := first_scale eq c mn
  exact impossible eq c mn ng (answer hc labels hr h mn sm u.1 l.1 f)

omit h in
include labels hr in
theorem excluded [IsAlgClosed K] (t : Narrow A Y w o) (nr : ρ≠0) (a : A.valuation w.a<1) :
    False := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  exact saturated hc labels hr (base_of hc t) (fifth_unit hc t nr hr labels) (extract hc t a)

#print axioms saturated
#print axioms displacement
#print axioms answer
#print axioms excluded
end UnitPhase
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
