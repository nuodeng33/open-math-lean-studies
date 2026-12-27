import FirstPoleWideOriginal
import FirstPoleError

/-! Bound the three products with the independent constant and their homogeneous layers. The odd bound can be enlarged before projection. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}

variable {T V W L P O : K[X]} {t c s r : K}


theorem Integral.enlarge (a : Integral v u T V W L P O) {b : Γ} (h : u≤b) :
    Integral v b T V W L P O := by
  have lift {F : K[X]} (g : (parityGrade v u).Good F) : (parityGrade v b).Good F :=
    fun i => ⟨(g i).1,fun k => ((g i).2 k).trans h⟩
  exact ⟨lift a.t,lift a.v0,lift a.w,lift a.l,lift a.p,lift a.o⟩

theorem Top.products (rows : Top T V W L P O t c s r)
    (a : Integral v u T V W L P O) (ht : v t≤1) (hs : v s≤1) (hr : v r≤u)
    (hu : u≤1) (two : v 2=1) :
    v (c*P.coeff 11)≤u ∧ v (c*s)≤1 ∧ v (c*r)≤u := by
  obtain ⟨hT,hV,hW,hL,hP,hO⟩ := a
  obtain ⟨h11,h10,h9⟩ := rows
  let e := P.coeff 11
  have he : v e≤u := (hP 11).2 (by decide)
  have sm {x y : K} (a : v x≤1) (b : v y≤u) : v (x*y)≤u := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le a).trans b
  have ms {x y : K} (a : v x≤u) (b : v y≤1) : v (x*y)≤u := by
    rw [mul_comm]
    exact sm b a
  have sq {x : K} (k : v x≤1) : v (x^2)≤1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le k
  have ce : v (c*e)≤u := by
    have eq : c*e=O.coeff 11-t*(P.coeff 7-e*V.coeff 4)+s*(e*W.coeff 2)+2*(s*r) := by
      unfold e
      linear_combination h11
    rw [eq]
    exact v.map_add_le (v.map_add_le (v.map_sub_le ((hO 11).2 (by decide))
      (sm ht (v.map_sub_le ((hP 7).2 (by decide)) (ms he (hV 4).1))))
        (sm hs (ms he (hW 2).1))) (sm two.le (sm hs hr))
  have y : v (V.coeff 6*P.coeff 8-P.coeff 6+
      e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5))≤1 :=
    v.map_add_le (v.map_sub_le (Six.times_bounded v (hV 6).1 (hP 8).1) (hP 6).1)
      (Six.times_bounded v (he.trans hu) (v.map_sub_le
        (v.map_sub_le (hT 7).1 (Six.times_bounded v (hW 1).1 (hV 6).1))
        (Six.times_bounded v (hT 10).1 (hV 5).1)))
  have cs : v (2*(c*s))≤1 := by
    have eq : 2*(c*s) = t^2*L.coeff 6-O.coeff 10-r^2+W.coeff 2*s^2+
        s*(P.coeff 8-T.coeff 9*e)-r*(W.coeff 2*e)-
        t*(V.coeff 6*P.coeff 8-P.coeff 6+
          e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5)) := by
      unfold e
      linear_combination -h10
    rw [eq]
    exact v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_add_le
      (v.map_sub_le (v.map_sub_le (Six.times_bounded v (sq ht) (hL 6).1)
        (hO 10).1) (sq (hr.trans hu))) (Six.times_bounded v (hW 2).1 (sq hs)))
      (Six.times_bounded v hs (v.map_sub_le (hP 8).1
        (Six.times_bounded v (hT 9).1 (he.trans hu)))))
      (Six.times_bounded v (hr.trans hu) (Six.times_bounded v (hW 2).1 (he.trans hu))))
      (Six.times_bounded v ht y)
  rw [map_mul,two,one_mul] at cs
  have hlo : v (V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
        e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5)) ≤ u := by
    exact v.map_add_le (v.map_sub_le (v.map_sub_le
      (ms ((hV 5).2 (by decide)) (hP 8).1) ((hP 5).2 (by decide)))
      (sm (hW 2).1 ((hP 7).2 (by decide))))
      (ms he (v.map_sub_le (v.map_sub_le (hT 6).1
        (Six.times_bounded v (hW 0).1 (hV 6).1)) (Six.times_bounded v (hT 9).1 (hV 5).1)))
  have cr : v (2*(c*r))≤u := by
    have eq : 2*(c*r) = t^2*L.coeff 5-O.coeff 9+V.coeff 6*(c*e)+
        W.coeff 1*s^2-2*V.coeff 6*(s*r)+s*(P.coeff 7-e*T.coeff 8)+r*P.coeff 8-
        t*(V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
          e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))-r*(e*T.coeff 9) := by
      unfold e
      linear_combination -h9
    rw [eq]
    exact v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_add_le (v.map_sub_le
      (v.map_add_le (v.map_add_le (v.map_sub_le
        (sm (sq ht) ((hL 5).2 (by decide))) ((hO 9).2 (by decide)))
        (sm (hV 6).1 ce)) (ms ((hW 1).2 (by decide)) (sq hs)))
      (sm (Six.times_bounded v two.le (hV 6).1) (sm hs hr)))
      (sm hs (v.map_sub_le ((hP 7).2 (by decide)) (ms he (hT 8).1))))
      (ms hr (hP 8).1)) (sm ht hlo)) (ms hr (Six.times_bounded v (he.trans hu) (hT 9).1))
  rw [map_mul,two,one_mul] at cr
  exact ⟨ce,cs,cr⟩

#print axioms Integral.enlarge
#print axioms Top.products
end

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}

variable {T V W L P O : K[X]} {t c s r : K}


theorem Integral.wide (a : Integral v u T V W L P O) {z : K}
    (hu : u≤1) (hz : v z≤1) (ht : v t≤1) (hs : v s≤1) (hr : v r≤u) :
    let g := parityGrade v u
    g.Good (Peak.Wide.lower T V W L P O z t s r) ∧
      g.Good (Peak.Wide.slope V L P z t s r) := by
  obtain ⟨hg,hv,hw,hl,hp,ho⟩ := a
  let g := parityGrade v u
  have even {z : K} (a : v z ≤ 1) : g.pure 0 z := ⟨a, fun h => False.elim (by omega)⟩
  have ht0 : g.pure 0 t := even ht
  have he : g.pure 11 (P.coeff 11) := hp 11
  have hr1 : g.pure 1 r := ⟨hr.trans hu,fun _ => hr⟩
  have htwo : g.pure 0 2 := by
    rw [show (2:K)=1+1 by ring]
    exact g.add g.one g.one
  have h2 : g.Good 2 := by
    simpa only [map_ofNat] using g.constant htwo
  have square {x : K} (h : v x≤1) : g.Good (C (x^2)) := by
    rw [pow_two]
    exact g.constant (g.mul (even h) (even h))
  have st : g.pure 2 s := ⟨hs,fun h => False.elim (by omega)⟩
  have hb : g.Good (Peak.Wide.B s r) :=
    g.good_add (g.mono st) (by simpa only [pow_one] using g.mono hr1)
  have hw0 := g.good_add (g.good_mul (g.constant ht0) hw) hb
  have q := g.good_add (g.good_mul (square ht) hw)
    (g.good_mul (g.constant (g.mul htwo ht0)) hb)
  have j3 : g.pure 3 (-(t*P.coeff 11)) :=
    g.period (by decide) (g.neg (g.mul ht0 he))
  have j1 : g.pure 1 (-(s*P.coeff 11)) :=
    g.period (by decide) (g.neg (g.mul st he))
  have jc : g.pure 0 (-t*(P.coeff 8-V.coeff 5*P.coeff 11)-r*P.coeff 11) := by
    have e : g.pure 0 (P.coeff 8) := g.period (by decide) (hp 8)
    have b : g.pure 0 (V.coeff 5*P.coeff 11) := g.period (by decide) (g.mul (hv 5) he)
    have c : g.pure 0 (r*P.coeff 11) := g.period (by decide) (g.mul hr1 he)
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact g.add (g.mul (g.neg ht0) (g.add e (g.neg b))) (g.neg c)
  have j : g.Good (Peak.Wide.J V P t s r) :=
    g.good_add (g.good_add (g.mono j3) (by simpa only [pow_one] using g.mono j1)) (g.constant jc)
  have quad0 := g.good_sub (g.good_sub (g.good_sub (g.good_mul (g.good_mul hb hb) hv)
    (g.good_mul (square hs) hg)) (g.good_mul q hl)) (g.good_mul hw0 j)
  have lin0 := g.good_add (g.good_mul hw0 hp) (g.good_mul hg j)
  have z0 := g.constant (even hz)
  have p : g.pure 3 (t*P.coeff 11) := g.period (by decide) (g.mul ht0 he)
  exact ⟨g.good_add (g.good_sub quad0 (g.good_mul z0 lin0)) (g.good_mul (square hz) ho),
    g.good_add (g.good_sub (g.good_sub (g.good_mul (g.good_mul h2 hb) hv)
      (g.good_mul z0 hp)) (g.good_mul (g.constant (g.mul htwo ht0)) hl)) (g.mono p)⟩

#print axioms Integral.wide
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
