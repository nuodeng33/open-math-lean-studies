import FirstPeakTiedSlots
import FirstPeakTied
import FirstPeakLimits

/-! Recover the seventh equation at a large constant without dividing any surviving pivot out of the system. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {z : K} (h : Model A.valuation Y w)
include h

theorem actual_zone : Zone (originalDiv Y w) := by
  have ok := sectionT_ok h.center w
  have ht := ok.cent
  have l := degree_drop_of_coeff
    (Nat.le_of_lt_succ (show (lOf Y (sectionT Y w)).natDegree<8 from l_bound h.center ht))
    ok.L7 (by decide)
  exact ⟨h.center,ht,v_top h.center ht,w_top h.center ht,(modByMonic_add_div _ _).symm,
    l,rfl,ok.L6,ok.L5⟩

variable [Algebra PencilField K] [CharZero (ResidueField A)]
    (hc : CenteredAtZero A.valuation) (tied : Tied A w)
include hc tied

theorem small_N {q : K} (hp : A.valuation (q*entry Y w)<1) :
    A.valuation (q*Constant.N Y w)<1 := by
  obtain ⟨_,j,m⟩ := h.read_auxiliary hc
  have r := (Head.main (shadow A w 0 0 0 0) (red A (entry Y w))).1
  have k := unit_read m (by
    rw [r]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by
      change red A w.a≠0
      rw [tied.1];exact one_ne_zero)) tied.2.1)
  rw [entry,(sectionT_ok h.center w).P11,←mul_assoc,map_mul,k,mul_one] at hp
  have e : w.x*Constant.J Y w=Constant.N Y w :=
    sub_eq_zero.mp ((Constant.seventh_identity h.center w).symm.trans (congrFun h.solve 0))
  rw [←e,←mul_assoc]
  exact Six.small_times _ hp j.1

omit h hc tied [Algebra PencilField K] [CharZero K] [CharZero (ResidueField A)] in
theorem column_special {a : Division K} {d : Division (ResidueField A)} {t c s r : K}
    {F G : ResidueField A}
    (y : Zone a)
    (v : ∀ i, reads A (a.V.coeff i) (d.V.coeff i))
    (k : reads A (2*(z*c)*(z*s)) F)
    (l : reads A ((z*c)*(2*(z*r)-z*a.V.coeff 6*a.P)) G)
    (e : A.valuation (z^2*c*a.P)<1)
    (n : A.valuation (z^2*c*a.N)<1) :
    reads A (z*c*cut a.V 7 (column a z (z*t) (z*s) (z*r))) (F*d.V.coeff 5+G*d.V.coeff 6) := by
  have j := (((k.mul (v 5)).add (l.mul (v 6))).add
    ((reads.of_lt e).mul (((v 6).mul (v 6)).sub (v 4)))).add (reads.of_lt n)
  rw [zero_mul,add_zero,add_zero] at j
  rw [cancel_seven y]
  exact j

omit h hc tied [Algebra PencilField K] [CharZero K] [CharZero (ResidueField A)] in
theorem reduce_three {q p : K} {u f g : ResidueField A} (m : q+p=0)
    (h1 : reads A q u) (h2 : reads A p (f+g)) : u+f+g=0 := by
  have o := h1.add h2
  have p0 : A.valuation (q+p)<1 := by rw [m,map_zero];exact zero_lt_one
  rw [add_assoc]
  exact o.2.symm.trans ((red_vanish o.1).mpr p0)

variable (m : Lens A w z) (ht : z*w.t=1)
include m ht

theorem tied_seven (s : red A (z*w.s)=0) (r : red A (z*w.r)=0)
    (hp : A.valuation (z^2*w.c*entry Y w)<1) :
    let d := monomialDiv A Y w
    cut d.V 7 (bottom d 0 1 0 0)+red A w.f*d.V.coeff 5+red A w.g*d.V.coeff 6=0 := by
  let a := originalDiv Y w
  let d := monomialDiv A Y w
  let l := cut a.V 7 (bottom a z (z*w.t) (z*w.s) (z*w.r))
  let u := cut a.V 7 (column a z (z*w.t) (z*w.s) (z*w.r))
  have y := actual_zone h
  have k : cut a.V 7 (cube a.W (z*w.t) (z*w.s) (z*w.r))=0 :=
    (cube_slots y.octic y.fourth _ _ _).1
  have eq : 0=z*l+z^2*w.c*u := k.symm.trans (normalized h z 7 (by decide))
  have combine : l+z*w.c*u=0 := by
    apply (mul_eq_zero.mp (show z*(l+z*w.c*u)=0 by linear_combination -eq)).resolve_left m.nz
  have a10 := (upper h hc m).ten
  have a9 := (upper h hc m).nine
  have v (i : ℕ) : reads A (a.V.coeff i) (d.V.coeff i) := (h.read_columns hc).1 i
  have b : reads A l (cut d.V 7
      (bottom d 0 (red A (z*w.t)) (red A (z*w.s)) (red A (z*w.r)))) :=
    (read_rows h hc z (z*w.t) (z*w.s) (z*w.r) m.small m.t m.s m.r 7).1
  have tr : red A (z*w.t)=1 := by rw [ht,red_one]
  rw [tr,s,r] at b
  have t10 : reads A (2*(z*w.c)*(z*w.s)) (red A w.f) := by
    simp only [tr,s,r,one_pow,one_mul,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,sub_zero] at a10
    exact a10
  have t9 : reads A ((z*w.c)*(2*(z*w.r)-z*(vOf Y (sectionT Y w)).coeff 6*entry Y w)) (red A w.g) := by
    simp only [tr,s,r,one_pow,one_mul,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,sub_zero] at a9
    exact a9
  have p9 : reads A ((z*w.c)*(2*(z*w.r)-z*a.V.coeff 6*a.P)) (red A w.g) := by
    change reads A ((z*w.c)*(2*(z*w.r)-z*(vOf Y (sectionT Y w)).coeff 6*entry Y w)) (red A w.g)
    exact t9
  have e0 : A.valuation (z^2*w.c*a.P)<1 := hp
  have n0 : A.valuation (z^2*w.c*a.N)<1 := small_N h hc tied hp
  have j := column_special (t:=w.t) (c:=w.c) (s:=w.s) (r:=w.r)
    (a:=a) (d:=d) (z:=z) (F:=red A w.f) (G:=red A w.g) y v t10 p9 e0 n0
  exact reduce_three (q:=l) (p:=z*w.c*u)
    (u:=cut d.V 7 (bottom d 0 1 0 0))
    (f:=red A w.f*d.V.coeff 5) (g:=red A w.g*d.V.coeff 6) combine b j

#print axioms column_special
#print axioms reduce_three
#print axioms actual_zone
#print axioms small_N
#print axioms tied_seven
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
