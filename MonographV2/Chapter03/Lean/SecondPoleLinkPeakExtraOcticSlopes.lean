import SecondPoleLinkPeakExtraOcticNarrow
import SecondPoleLinkPeakExtraOcticFactorsB
import SecondPoleLinkPeakExtraOcticCast0
import SecondPoleLinkPeakExtraOcticCast1
import SecondPoleLinkPeakExtraOcticCast2

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ U V : Γ} {x y p q r s : K} {m n : ℕ}


theorem Mark.weigh {z α d : K}
    (h : Mark v μ δ U V n x p r) (k : δ*width U V n≤v α) (na : α≠0)
    (tiny : Tiny v μ (v α) (r-s))
    (e : z=d*((p+μ*s)/α)) (t : v d=1) :
    v (μ^(layer n)*(d*x)/α-z)<1 := by
  have a := v.map_add_lt (h.line.rest.trans_le k) tiny.lt
  rw [show μ^(layer n)*x-p-μ*r+μ*(r-s)=μ^(layer n)*x-(p+μ*s) by ring] at a
  have b := pos_of_ne_zero ((_root_.map_ne_zero v).mpr na)
  rw [e,show μ^(layer n)*(d*x)/α-d*((p+μ*s)/α)=d*((μ^(layer n)*x-(p+μ*s))/α) by ring,
    map_mul,t,one_mul,map_div₀,div_lt_one₀ b]
  exact a

/-- An affine identity is compared at the two fixed normalized inputs
zero and one. No inversion of a row coefficient is needed. -/
theorem blend {c g u w a b : K}
    (hc : 1<v (μ^3*c)) (hg : μ^3*g=1)
    (s : c*(u-w)= -g*w)
    (hu : v (u-a)<1) (hw : v (w-b)<1) (hb : v b≤1) : v (a-b)<1 := by
  have hp := zero_lt_one.trans hc
  have k : u-w= -(μ^3*c)⁻¹*w := by
    apply mul_left_cancel₀ (v.pos_iff.mp hp)
    rw [←mul_assoc _ _ w,mul_neg,mul_inv_cancel₀ (v.pos_iff.mp hp),neg_mul,one_mul,
      mul_assoc,s,←mul_assoc,mul_neg,hg,neg_mul,one_mul]
  have m : v w≤1 := by
    have h := v.map_add_le hw.le hb
    rwa [sub_add_cancel] at h
  have sm : v (u-w)<1 := by
    rw [k,map_mul,v.map_neg,map_inv₀]
    exact (mul_le_of_le_one_right zero_le m).trans_lt (inv_lt_one_of_one_lt₀ hc)
  rw [show a-b=(u-w)-((u-a)-(w-b)) by ring]
  exact v.map_sub_lt sm (v.map_sub_lt hu hw)

#print axioms Mark.weigh
#print axioms blend
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 27000
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ A B t c s r g : K} {δ I J : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K}

theorem observe4 (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) :
    v (μ^4*(27*(raw4 V W P O t c s r))/(A*B)-value4 (sample x μ t c s r A B))<1 := by
  have scalar : v 27=1 := by simpa only [Nat.cast_ofNat] using k.num 27 (by decide)
  exact (generic4 l h b).weigh (by rw [map_mul v A B,show width I J 21=I*J from rfl,←mul_assoc];exact ab) (mul_ne_zero ha hb) (by rw [map_mul v A B];exact filter4 k) (clear4 x μ t c s r A B ha hb) scalar

theorem slope4 (ha : A≠0) (hb : B≠0)
    (k0 : Radius v μ (v A) (v B) x t 0 s r) (k1 : Radius v μ (v A) (v B) x t g s r)
    (ab : δ*I*J≤v A*v B) (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b0 : Band v μ δ I J t 0 s r) (b1 : Band v μ δ I J t g s r)
    (hc : 1<v (μ^3*c)) (hg : μ^3*g=1) (bound : v (value4 (sample x μ t 0 s r A B))≤1) :
    v (value4 (sample x μ t g s r A B)-value4 (sample x μ t 0 s r A B))<1 := by
  refine blend hc hg ?_ (observe4 ha hb k1 ab l h b1)
    (observe4 ha hb k0 ab l h b0) bound
  have row := d.fourth
  unfold raw4 at row ⊢
  linear_combination (μ^4*27*g/(A*B))*row

#print axioms observe4
#print axioms slope4

theorem observe5 (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (bj : v B≤J)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) :
    v (μ^5*(3*(raw5 V W P L O t c s))/A-value5 (sample x μ t c s r A B))<1 := by
  have scalar : v 3=1 := by simpa only [Nat.cast_ofNat] using k.num 3 (by decide)
  exact (generic5 l h b).weigh (pair_left k.cond.b bj ab) ha (filter5 k) (clear5 x μ t c s r A B ha hb) scalar

theorem slope5 (ha : A≠0) (hb : B≠0)
    (k0 : Radius v μ (v A) (v B) x t 0 s r) (k1 : Radius v μ (v A) (v B) x t g s r)
    (ab : δ*I*J≤v A*v B) (bj : v B≤J) (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b0 : Band v μ δ I J t 0 s r) (b1 : Band v μ δ I J t g s r)
    (hc : 1<v (μ^3*c)) (hg : μ^3*g=1) (bound : v (value5 (sample x μ t 0 s r A B))≤1) :
    v (value5 (sample x μ t g s r A B)-value5 (sample x μ t 0 s r A B))<1 := by
  refine blend hc hg ?_ (observe5 ha hb k1 ab bj l h b1)
    (observe5 ha hb k0 ab bj l h b0) bound
  have row := d.fifth
  unfold raw5 at row ⊢
  linear_combination (μ^5*3*g/A)*row

#print axioms observe5
#print axioms slope5

theorem observe6 (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (ai : v A≤I)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) :
    v (μ^5*(3*(raw6 T V W P L O t c s r))/B-value6 (sample x μ t c s r A B))<1 := by
  have scalar : v 3=1 := by simpa only [Nat.cast_ofNat] using k.num 3 (by decide)
  exact (generic6 l h b).weigh (pair_right k.cond.a ai ab) hb (filter6 k) (clear6 x μ t c s r A B ha hb) scalar

theorem slope6 (ha : A≠0) (hb : B≠0)
    (k0 : Radius v μ (v A) (v B) x t 0 s r) (k1 : Radius v μ (v A) (v B) x t g s r)
    (ab : δ*I*J≤v A*v B) (ai : v A≤I) (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b0 : Band v μ δ I J t 0 s r) (b1 : Band v μ δ I J t g s r)
    (hc : 1<v (μ^3*c)) (hg : μ^3*g=1) (bound : v (value6 (sample x μ t 0 s r A B))≤1) :
    v (value6 (sample x μ t g s r A B)-value6 (sample x μ t 0 s r A B))<1 := by
  refine blend hc hg ?_ (observe6 ha hb k1 ab ai l h b1)
    (observe6 ha hb k0 ab ai l h b0) bound
  have row := d.sixth
  unfold raw6 at row ⊢
  linear_combination (μ^5*3*g/B)*row

#print axioms observe6
#print axioms slope6

theorem observe7 (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) :
    v (μ^5*(18*(raw7 Y T V W P L O t c s r))/(A*B)-value7 (sample x μ t c s r A B))<1 := by
  have scalar : v 18=1 := by simpa only [Nat.cast_ofNat] using k.num 18 (by decide)
  exact (generic7 l h b).weigh (by rw [map_mul v A B,show width I J 25=I*J from rfl,←mul_assoc];exact ab) (mul_ne_zero ha hb) (by rw [map_mul v A B];exact filter7 k) (clear7 x μ t c s r A B ha hb) scalar

theorem slope7 (ha : A≠0) (hb : B≠0)
    (k0 : Radius v μ (v A) (v B) x t 0 s r) (k1 : Radius v μ (v A) (v B) x t g s r)
    (ab : δ*I*J≤v A*v B) (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b0 : Band v μ δ I J t 0 s r) (b1 : Band v μ δ I J t g s r)
    (hc : 1<v (μ^3*c)) (hg : μ^3*g=1) (bound : v (value7 (sample x μ t 0 s r A B))≤1) :
    v (value7 (sample x μ t g s r A B)-value7 (sample x μ t 0 s r A B))<1 := by
  refine blend hc hg ?_ (observe7 ha hb k1 ab l h b1)
    (observe7 ha hb k0 ab l h b0) bound
  have row := d.seventh
  unfold raw7 raw5 raw6 base7 at row ⊢
  linear_combination (μ^5*18*g/(A*B))*row

#print axioms observe7
#print axioms slope7

theorem observe8 (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (bj : v B≤J) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) :
    v (μ^6*(3*(Final.row6 T V W P L O t c s))/A-value8 (sample x μ t c s r A B))<1 := by
  have scalar : v 3=1 := by simpa only [Nat.cast_ofNat] using k.num 3 (by decide)
  exact (generic8 a l h b).weigh (pair_left k.cond.b bj ab) ha (filter8 k) (clear8 x μ t c s r A B ha hb) scalar

theorem slope8 (ha : A≠0) (hb : B≠0)
    (k0 : Radius v μ (v A) (v B) x t 0 s r) (k1 : Radius v μ (v A) (v B) x t g s r)
    (ab : δ*I*J≤v A*v B) (bj : v B≤J) (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b0 : Band v μ δ I J t 0 s r) (b1 : Band v μ δ I J t g s r)
    (hc : 1<v (μ^3*c)) (hg : μ^3*g=1) (bound : v (value8 (sample x μ t 0 s r A B))≤1) :
    v (value8 (sample x μ t g s r A B)-value8 (sample x μ t 0 s r A B))<1 := by
  refine blend hc hg ?_ (observe8 ha hb k1 ab bj a l h b1)
    (observe8 ha hb k0 ab bj a l h b0) bound
  have row := d.eighth
  unfold Final.row6 at row ⊢
  linear_combination (μ^6*3*g/A)*row

#print axioms observe8
#print axioms slope8

theorem observe9 (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (ai : v A≤I) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) :
    v (μ^6*(9*(Final.row5 T V W P L O t c s r))/B-value9 (sample x μ t c s r A B))<1 := by
  have scalar : v 9=1 := by simpa only [Nat.cast_ofNat] using k.num 9 (by decide)
  exact (generic9 a l h b).weigh (pair_right k.cond.a ai ab) hb (filter9 k) (clear9 x μ t c s r A B ha hb) scalar

theorem slope9 (ha : A≠0) (hb : B≠0)
    (k0 : Radius v μ (v A) (v B) x t 0 s r) (k1 : Radius v μ (v A) (v B) x t g s r)
    (ab : δ*I*J≤v A*v B) (ai : v A≤I) (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b0 : Band v μ δ I J t 0 s r) (b1 : Band v μ δ I J t g s r)
    (hc : 1<v (μ^3*c)) (hg : μ^3*g=1) (bound : v (value9 (sample x μ t 0 s r A B))≤1) :
    v (value9 (sample x μ t g s r A B)-value9 (sample x μ t 0 s r A B))<1 := by
  refine blend hc hg ?_ (observe9 ha hb k1 ab ai a l h b1)
    (observe9 ha hb k0 ab ai a l h b0) bound
  have row := d.ninth
  unfold Final.row5 at row ⊢
  linear_combination (μ^6*9*g/B)*row

#print axioms observe9
#print axioms slope9

theorem observe10 (ha : A≠0) (hb : B≠0)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) :
    v (μ^6*(6*(Final.row3 T V W P L O t c s r))/(A*B)-value10 (sample x μ t c s r A B))<1 := by
  have scalar : v 6=1 := by simpa only [Nat.cast_ofNat] using k.num 6 (by decide)
  exact (generic10 a l h b).weigh (by rw [map_mul v A B,show width I J 29=I*J from rfl,←mul_assoc];exact ab) (mul_ne_zero ha hb) (by rw [map_mul v A B];exact filter10 k) (clear10 x μ t c s r A B ha hb) scalar

theorem slope10 (ha : A≠0) (hb : B≠0)
    (k0 : Radius v μ (v A) (v B) x t 0 s r) (k1 : Radius v μ (v A) (v B) x t g s r)
    (ab : δ*I*J≤v A*v B) (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b0 : Band v μ δ I J t 0 s r) (b1 : Band v μ δ I J t g s r)
    (hc : 1<v (μ^3*c)) (hg : μ^3*g=1) (bound : v (value10 (sample x μ t 0 s r A B))≤1) :
    v (value10 (sample x μ t g s r A B)-value10 (sample x μ t 0 s r A B))<1 := by
  refine blend hc hg ?_ (observe10 ha hb k1 ab a l h b1)
    (observe10 ha hb k0 ab a l h b0) bound
  have row := d.tenth
  unfold Final.row3 at row ⊢
  linear_combination (μ^6*6*g/(A*B))*row

#print axioms observe10
#print axioms slope10

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
