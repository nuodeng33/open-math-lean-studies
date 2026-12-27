import SecondPoleLinkPeakExtraOcticCast0
import SecondPoleLinkPeakExtraOcticCast1
import SecondPoleLinkPeakExtraOcticCast2
import SecondPoleLinkPeakExtraOcticFactorsB
import SecondPoleLinkPeakExtraOcticFactorsM

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ U V Δ : Γ} {x y p q r s : K} {m n : ℕ}

theorem Mark.sensitive {z α : K}
    (h : Mark v μ δ U V n x p r) (d : δ<Δ) (k : δ*width U V n≤v α) (na : α≠0)
    (tiny : Tiny v μ (Δ*v α) (r-s))
    (e : z=3*((p+μ*s)/α)) (t : v 3=1) :
    v (μ^(layer n)*(3*x)/α-z)<Δ := by
  have b := pos_of_ne_zero ((_root_.map_ne_zero v).mpr na)
  have j := h.line.tight.trans_lt ((mul_le_mul_of_nonneg_left k zero_le).trans_lt
    (mul_lt_mul_of_pos_right d b))
  have a := v.map_add_lt j tiny.lt
  rw [show μ^(layer n)*x-p-μ*r+μ*(r-s)=μ^(layer n)*x-(p+μ*s) by ring] at a
  rw [e,show μ^(layer n)*(3*x)/α-3*((p+μ*s)/α)=3*((μ^(layer n)*x-(p+μ*s))/α) by ring,
    map_mul,t,one_mul,map_div₀,div_lt_iff₀ b]
  exact a

#print axioms Mark.sensitive
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {μ : K} {δ I J Δ : Γ}
    {x : Upper.Raw K} {Y T V W P L Q O : ℕ→K} {t c s r : K}

theorem sharp4 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (w : Narrow v μ (v A) (v B) x Δ) (eδ : δ<Δ)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B)
    (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value4 (sample x μ t c s r A B))<Δ := by
  have p := physical4 d l h b
  have e := p.refined (by change δ*(I*J)≤v A*v B;rw [←mul_assoc];exact ab) (mul_pos k.cond.a k.cond.b) eδ (filter4At k w)
  have hp : 0<v (A*B) := pos_of_ne_zero ((_root_.map_ne_zero v).mpr (mul_ne_zero ha hb))
  have scalar : v 27=1 := by simpa only [Nat.cast_ofNat] using k.num 27 (by decide)
  rw [clear4 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_iff₀ hp,map_mul]
  exact e

#print axioms sharp4

theorem sharp5 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (w : Narrow v μ (v A) (v B) x Δ) (eδ : δ<Δ)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (hj : v B≤J)
    (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value5 (sample x μ t c s r A B))<Δ := by
  have p := physical5 d l h b
  have e := p.refined (pair_left k.cond.b hj ab) k.cond.a eδ (filter5At k w)
  have hp : 0<v A := pos_of_ne_zero ((_root_.map_ne_zero v).mpr ha)
  have scalar : v 3=1 := by simpa only [Nat.cast_ofNat] using k.num 3 (by decide)
  rw [clear5 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_iff₀ hp]
  exact e

#print axioms sharp5

theorem sharp6 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (w : Narrow v μ (v A) (v B) x Δ) (eδ : δ<Δ)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (hi : v A≤I)
    (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value6 (sample x μ t c s r A B))<Δ := by
  have p := physical6 d l h b
  have e := p.refined (pair_right k.cond.a hi ab) k.cond.b eδ (filter6At k w)
  have hp : 0<v B := pos_of_ne_zero ((_root_.map_ne_zero v).mpr hb)
  have scalar : v 3=1 := by simpa only [Nat.cast_ofNat] using k.num 3 (by decide)
  rw [clear6 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_iff₀ hp]
  exact e

#print axioms sharp6

theorem sharp7 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (w : Narrow v μ (v A) (v B) x Δ) (eδ : δ<Δ)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B)
    (d : Lower Y T V W P L O t c s r)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value7 (sample x μ t c s r A B))<Δ := by
  have p := physical7 d l h b
  have e := p.refined (by change δ*(I*J)≤v A*v B;rw [←mul_assoc];exact ab) (mul_pos k.cond.a k.cond.b) eδ (filter7At k w)
  have hp : 0<v (A*B) := pos_of_ne_zero ((_root_.map_ne_zero v).mpr (mul_ne_zero ha hb))
  have scalar : v 18=1 := by simpa only [Nat.cast_ofNat] using k.num 18 (by decide)
  rw [clear7 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_iff₀ hp,map_mul]
  exact e

#print axioms sharp7

theorem sharp8 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (w : Narrow v μ (v A) (v B) x Δ) (eδ : δ<Δ)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (hj : v B≤J)
    (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value8 (sample x μ t c s r A B))<Δ := by
  have p := physical8 d a l h b
  have e := p.refined (pair_left k.cond.b hj ab) k.cond.a eδ (filter8At k w)
  have hp : 0<v A := pos_of_ne_zero ((_root_.map_ne_zero v).mpr ha)
  have scalar : v 3=1 := by simpa only [Nat.cast_ofNat] using k.num 3 (by decide)
  rw [clear8 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_iff₀ hp]
  exact e

#print axioms sharp8

theorem sharp9 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (w : Narrow v μ (v A) (v B) x Δ) (eδ : δ<Δ)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (hi : v A≤I)
    (d : Lower Y T V W P L O t c s r) (a : Final.Tail T V P Q)
    (l : Front.Relation Y T Q O) (h : Data v μ δ I J x Y T V W P L)
    (b : Band v μ δ I J t c s r) : v (value9 (sample x μ t c s r A B))<Δ := by
  have p := physical9 d a l h b
  have e := p.refined (pair_right k.cond.a hi ab) k.cond.b eδ (filter9At k w)
  have hp : 0<v B := pos_of_ne_zero ((_root_.map_ne_zero v).mpr hb)
  have scalar : v 9=1 := by simpa only [Nat.cast_ofNat] using k.num 9 (by decide)
  rw [clear9 x μ t c s r A B ha hb,map_mul,map_div₀,scalar,one_mul,div_lt_iff₀ hp]
  exact e

#print axioms sharp9

theorem sharpA0 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (h : Data v μ δ I J x Y T V W P L)
    (w : Narrow v μ (v A) (v B) x Δ) (eδ : δ<Δ)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (bj : v B≤J) :
    v (μ^3*(3*(Upper.c0 V P))/A-valueA0 (sample x μ t c s r A B))<Δ := by
  have p : Mark v μ δ I J 14 (Upper.c0 V P) (mainA0 x μ t c s r) (corrA0 x μ t c s r) := h.c0
  exact p.sensitive eδ (pair_left k.cond.b bj ab) ha (filterA0At k w) (clearA0 x μ t c s r A B ha hb) h.three

#print axioms sharpA0

theorem sharpA1 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (h : Data v μ δ I J x Y T V W P L)
    (w : Narrow v μ (v A) (v B) x Δ) (eδ : δ<Δ)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (bj : v B≤J) :
    v (μ^2*(3*(Upper.c1 V W L))/A-valueA1 (sample x μ t c s r A B))<Δ := by
  have p : Mark v μ δ I J 10 (Upper.c1 V W L) (mainA1 x μ t c s r) (corrA1 x μ t c s r) := h.c1
  exact p.sensitive eδ (pair_left k.cond.b bj ab) ha (filterA1At k w) (clearA1 x μ t c s r A B ha hb) h.three

#print axioms sharpA1

theorem sharpB0 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (h : Data v μ δ I J x Y T V W P L)
    (w : Narrow v μ (v A) (v B) x Δ) (eδ : δ<Δ)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (ai : v A≤I) :
    v (μ^3*(3*(Upper.d0 V P))/B-valueB0 (sample x μ t c s r A B))<Δ := by
  have p : Mark v μ δ I J 15 (Upper.d0 V P) (mainB0 x μ t c s r) (corrB0 x μ t c s r) := h.d0
  exact p.sensitive eδ (pair_right k.cond.a ai ab) hb (filterB0At k w) (clearB0 x μ t c s r A B ha hb) h.three

#print axioms sharpB0

theorem sharpB1 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0)
    (h : Data v μ δ I J x Y T V W P L)
    (w : Narrow v μ (v A) (v B) x Δ) (eδ : δ<Δ)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) (ai : v A≤I) :
    v (μ^2*(3*(Upper.d1 V W P L))/B-valueB1 (sample x μ t c s r A B))<Δ := by
  have p : Mark v μ δ I J 11 (Upper.d1 V W P L) (mainB1 x μ t c s r) (corrB1 x μ t c s r) := h.d1
  exact p.sensitive eδ (pair_right k.cond.a ai ab) hb (filterB1At k w) (clearB1 x μ t c s r A B ha hb) h.three

#print axioms sharpB1

theorem sharpM0 [CharZero K] {A B : K} (ha : A≠0) (hb : B≠0) {D E F Z : ℕ→K} (chain : Chain V W Q D E F Z) (l : Front.Relation Y T Q O)
    (h : Data v μ δ I J x Y T V W P L)
    (w : Narrow v μ (v A) (v B) x Δ) (eδ : δ<Δ)
    (k : Radius v μ (v A) (v B) x t c s r) (ab : δ*I*J≤v A*v B) :
    v (μ^3*(3*(8*Z 0-Y 30*Upper.d0 V P-Y 29*Upper.c0 V P))/(A*B)-valueM0 (sample x μ t c s r A B))<Δ := by
  have p : Mark v μ δ I J 17 (8*Z 0-Y 30*Upper.d0 V P-Y 29*Upper.c0 V P) (mainM0 x μ t c s r) (corrM0 x μ t c s r) := chain.m17 l h
  exact p.sensitive eδ (show δ*width I J 17≤v (A*B) by rw [map_mul,show width I J 17=I*J from rfl,←mul_assoc];exact ab) (mul_ne_zero ha hb) (by rw [map_mul v A B];exact filterM0At k w) (clearM0 x μ t c s r A B ha hb) h.three

#print axioms sharpM0

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Sector
