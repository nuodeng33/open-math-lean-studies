import FirstPeakSixWide

/-! Two strict inequalities and the exact balance for a sixth direction when the quartic pole dominates. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K}
    (h : Model A.valuation Y w) (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a<1) (b : A.valuation w.b<1)
    (f : A.valuation w.f=1) (g : A.valuation w.g<1) (t : 1<A.valuation w.t)

include h hc a b f g t

theorem sixth_balance (m : Lens A w w.t⁻¹) :
    let v := A.valuation
    1<v w.s ∧ v w.s<v w.t ∧ v w.r<v w.s ∧
      v w.t<v w.c ∧ v w.c<v w.t^2 ∧ v w.c*v w.s=v w.t^2 := by
  let v := A.valuation
  let z := w.t⁻¹
  obtain ⟨s,r⟩ := sixth_pairs h hc a b f g t m
  have two : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have e : v (2*(z*w.c)*(z*w.s))=1 := unit_read s (fun e => ((red_vanish h.f).mp e).ne f)
  have d : v (2*(z*w.c)*(z*w.r))<1 := (red_vanish r.1).mp r.2
  rw [map_mul,map_mul,two,one_mul] at e d
  obtain ⟨q,x,_⟩ := sixth_thin h hc a b f t m
  have high : 1<v (z*w.c) := by
    by_contra! k
    exact e.ge.not_gt ((mul_le_of_le_one_left zero_le k).trans_lt x)
  have pos := zero_lt_one.trans t
  have pn : 0<v z := v.pos_iff.mpr m.nz
  have low : v w.r<v w.s := by
    have k : v (z*w.r)<v (z*w.s) :=
      (mul_lt_mul_iff_right₀ (zero_lt_one.trans high)).mp (d.trans_eq e.symm)
    rw [map_mul,map_mul] at k
    exact (mul_lt_mul_iff_right₀ pn).mp k
  have small : v w.s<v w.t := by
    rw [map_mul,map_inv₀,inv_mul_lt_iff₀ pos,mul_one] at x
    exact x
  have large : v w.t<v w.c := by
    unfold z at high
    rw [map_mul,map_inv₀,lt_inv_mul_iff₀ pos,mul_one] at high
    exact high
  have upper : v w.c<v w.t^2 := by
    rw [inv_pow,map_mul,map_inv₀,map_pow,inv_mul_lt_iff₀ (pow_pos pos _),mul_one] at q
    exact q
  have eq : v w.c*v w.s=v w.t^2 := by
    have h' : v ((w.t^2)⁻¹*(w.c*w.s))=1 := by
      rw [←inv_pow,sq,mul_mul_mul_comm,map_mul]
      exact e
    rw [map_mul,map_inv₀,map_pow,map_mul,inv_mul_eq_one₀ (pow_pos pos _).ne'] at h'
    exact h'.symm
  exact ⟨by
    by_contra! le
    exact upper.not_ge (eq.symm.trans_le (mul_le_of_le_one_right zero_le le)),
    small,low,large,upper,eq⟩

#print axioms sixth_balance
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
