import SecondFiniteValuationGrade
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import SecondPoleLinkPurePolynomial
import SecondPoleLinkHighExpansion
import SixthReciprocalTruncation

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000

variable {R E : Type} [CommRing R] [Field E] (g : Grade R)

/-- The scalar and one direction read on the graded ring. The second map is
only required to preserve products whose selected coefficient is read. -/
structure Column (R E : Type) [CommRing R] [Field E] (g : Grade R) where
  χ : ℕ
  range : χ=2 ∨ χ=1
  fst : R → E
  snd : R → E
  fst_zero : fst 0=0
  snd_zero : snd 0=0
  fst_one : fst 1=1
  fst_vanish {j : ℕ} {x : R} : g.pure j x → j%4≠0 → fst x=0
  fst_add {x y : R} : g.pure 0 x → g.pure 0 y → fst (x+y)=fst x+fst y
  snd_add {x y : R} : g.pure χ x → g.pure χ y → snd (x+y)=snd x+snd y
  fst_mul {i j : ℕ} {x y : R} : g.pure i x → g.pure j y → fst (x*y)=fst x*fst y
  snd_mul {i j : ℕ} {x y : R} : (i+j)%4=χ →
    g.pure i x → g.pure j y → snd (x*y)=fst x*snd y+snd x*fst y

variable {g}

namespace Column

theorem map_sum {X : Type} (g : Grade R) (h : R → E) (j : ℕ)
    (h0 : h 0=0) (hadd : ∀ {x y}, g.pure j x → g.pure j y → h (x+y)=h x+h y)
    (s : Finset X) (f : X → R) (hs : ∀ k∈s, g.pure j (f k)) :
    h (∑ k∈s, f k)=∑ k∈s, h (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,h0]
  | @insert a s ha ih =>
    have ht : ∀ k∈s, g.pure j (f k) := fun k hk => hs k (mem_insert_of_mem hk)
    rw [sum_insert ha,sum_insert ha,hadd (hs _ (mem_insert_self ..)) (g.sum _ _ _ ht),ih ht]

theorem sieve (n k q : ℕ) (hk : k≤q) (hq : q<4)
    (f : ℕ → E) (hz : ∀ j, j<4*n+q+1 → j%4≠k → f j=0) :
    ∑ j∈Finset.range (4*n+q+1), f j=∑ j∈Finset.range (n+1), f (4*j+k) := by
  let u (j : ℕ) := 4*j+k
  have sub : (Finset.range (n+1)).image u ⊆ Finset.range (4*n+q+1) := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    rw [mem_range] at hl ⊢
    unfold u
    omega
  have zero : ∀ j∈Finset.range (4*n+q+1), j∉(Finset.range (n+1)).image u → f j=0 := by
    intro j hj hn
    rw [mem_range] at hj
    apply hz _ hj
    intro hj'
    apply hn
    exact mem_image.mpr ⟨j/4,mem_range.mpr (by omega),show u (j/4)=j by unfold u;omega⟩
  rw [←Finset.sum_subset sub zero,Finset.sum_image]
  intro a _ b _ h
  unfold u at h
  omega

variable (p : Column R E g)
def b (f : R[X]) (i : ℕ) := p.fst (f.coeff (4*i))
def d (f : R[X]) (i : ℕ) := p.snd (f.coeff (4*i+p.χ))

theorem b_add {f h : R[X]} (hf : g.Good f) (hh : g.Good h) (n : ℕ) :
    p.b (f+h) n=p.b f n+p.b h n := by
  rw [b,coeff_add,p.fst_add (g.period (by omega) (hf (4*n))) (g.period (by omega) (hh (4*n)))]
  rfl

theorem d_add {f h : R[X]} (hf : g.Good f) (hh : g.Good h) (n : ℕ) :
    p.d (f+h) n=p.d f n+p.d h n := by
  rw [d,coeff_add,p.snd_add (g.period (by omega) (hf (4*n+p.χ))) (g.period (by omega) (hh (4*n+p.χ)))]
  rfl

theorem b_mul {f h : R[X]} (hf : g.Good f) (hh : g.Good h) (n : ℕ) :
    p.b (f*h) n=∑ j∈Finset.range (n+1), p.b f j*p.b h (n-j) := by
  let z := 4*n
  let u (k : ℕ) := p.fst (f.coeff k)*p.fst (h.coeff (z-k))
  have hsum : p.b (f*h) n=∑ k∈Finset.range (z+1), u k := by
    rw [b,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [map_sum g p.fst 0 p.fst_zero p.fst_add]
    · apply sum_congr rfl
      intro k _
      exact p.fst_mul (hf k) (hh (4*n-k))
    intro k hk
    rw [mem_range] at hk
    exact g.period (by omega) (g.mul (hf k) (hh (4*n-k)))
  have hz (k : ℕ) (_ : k<4*n+0+1) (hk : k%4≠0) : u k=0 := by
    unfold u
    rw [p.fst_vanish (hf k) hk,zero_mul]
  rw [hsum,sieve n 0 0 le_rfl (by decide) u hz]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  unfold u z b
  rw [show 4*n-(4*j+0)=4*(n-j) by omega,Nat.add_zero]

theorem d_mul {f h : R[X]} (hf : g.Good f) (hh : g.Good h) (n : ℕ) :
    p.d (f*h) n=
      (∑ j∈Finset.range (n+1), p.b f j*p.d h (n-j))+
      ∑ j∈Finset.range (n+1), p.d f j*p.b h (n-j) := by
  let z := 4*n+p.χ
  have hq : p.χ<4 := by have := p.range;omega
  let u (k : ℕ) := p.fst (f.coeff k)*p.snd (h.coeff (z-k))
  let w (k : ℕ) := p.snd (f.coeff k)*p.fst (h.coeff (z-k))
  have hsum : p.d (f*h) n=∑ k∈Finset.range (z+1), (u k+w k) := by
    rw [d,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [map_sum g p.snd p.χ p.snd_zero p.snd_add]
    · apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      exact p.snd_mul (by omega) (hf k) (hh (z-k))
    intro k hk
    rw [mem_range] at hk
    exact g.period (by omega) (g.mul (hf k) (hh (4*n+p.χ-k)))
  have hu (k : ℕ) (_ : k<4*n+p.χ+1) (hk : k%4≠0) : u k=0 := by
    unfold u
    rw [p.fst_vanish (hf k) hk,zero_mul]
  have hw (k : ℕ) (h : k<4*n+p.χ+1) (hk : k%4≠p.χ) : w k=0 := by
    unfold w
    rw [p.fst_vanish (hh (z-k)) (by unfold z;omega),mul_zero]
  rw [hsum,sum_add_distrib,sieve n 0 p.χ (Nat.zero_le _) hq u hu,sieve n p.χ p.χ le_rfl hq w hw]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    unfold u z b d
    rw [show 4*n+p.χ-(4*j+0)=4*(n-j)+p.χ by omega,Nat.add_zero]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  unfold w z b d
  rw [show 4*n+p.χ-(4*j+p.χ)=4*(n-j) by omega]

#print axioms map_sum
#print axioms sieve
#print axioms b_mul
#print axioms d_mul

end Column
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Column
open Polynomial MultiplicationBudget.StagesB OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {R E : Type} [CommRing R] [Field E] {g : Grade R} (p : Column R E g)

theorem b_above {P : R[X]} {m : ℕ} (h : P.natDegree≤m) (j : ℕ) (hj : m<4*j) :
    p.b P j=0 := by rw [b,coeff_eq_zero_above h hj,p.fst_zero]

theorem d_above {P : R[X]} {m : ℕ} (h : P.natDegree≤m) (j : ℕ) (hj : m≤4*j) :
    p.d P j=0 := by
  have := p.range
  rw [d,coeff_eq_zero_above h (by omega : m<4*j+p.χ),p.snd_zero]

variable [Nontrivial R]

theorem pure_intercept_remainder {Y T : R[X]} (hY : Centered Y 32) (ht : Centered T 12)
    (hP : g.Good (pOf Y T)) (hV : g.Good (vOf Y T))
    (h2 : p.d (pOf Y T) 2=0)
    (h0 : p.d (shiftR0 (Y/ₘT) (vOf Y T)) 1=0) :
    p.d (pOf Y T) 1=p.d (vOf Y T) 1*p.b (pOf Y T) 2 := by
  let V := vOf Y T
  let P := pOf Y T
  let D := P/ₘV
  let H := P%ₘV
  have hv : Centered V 8 := v_top hY ht
  have hb : D.natDegree≤3 := by
    have h : P.natDegree<12 := p_bound ht
    unfold D
    rw [natDegree_divByMonic _ hv.monic,hv.degree]
    omega
  have hr : H.natDegree≤7 := Nat.le_of_lt_succ (rem_bound hv.monic hv.degree (by decide))
  have hq : Y/ₘT=P+V*T := by rw [mul_comm V T];exact (modByMonic_add_div (Y/ₘT) T).symm
  have he : p.d H 1=0 := by
    unfold shiftR0 at h0
    rw [hq,add_modByMonic,self_mul_modByMonic hv.monic,add_zero] at h0
    exact h0
  obtain ⟨hd,hh⟩ := g.good_div_mod P V hP hV hv.monic (by rw [hv.degree])
  change g.Good V at hV
  change g.Good D at hd
  change g.Good H at hh
  have hprod : g.Good (V*D) := g.good_mul hV hd
  have hsum : P=H+V*D := (modByMonic_add_div P V).symm
  have hB : p.b V 2=1 := by change p.fst (V.coeff 8)=1;rw [hv.top,p.fst_one]
  have hD : p.d V 2=0 := p.d_above hv.degree.le _ (by decide)
  have hb1 := p.b_above hb 1 (by decide)
  have hb2 := p.b_above hb 2 (by decide)
  have hd1 := p.d_above hb 1 (by decide)
  have hd2 := p.d_above hb 2 (by decide)
  have hE : p.b P 2=p.b D 0 := by
    rw [hsum,p.b_add hh hprod,p.b_above hr _ (by decide),p.b_mul hV hd]
    norm_num [Finset.sum_range_succ,hb1,hb2,hB]
  have hd0 : p.d D 0=0 := by
    change p.d P 2=0 at h2
    rw [hsum,p.d_add hh hprod,p.d_above hr _ (by decide),p.d_mul hV hd] at h2
    norm_num [Finset.sum_range_succ,hb1,hb2,hB,hD,hd1,hd2] at h2
    exact h2
  change p.d P 1=p.d V 1*p.b P 2
  rw [hE,hsum,p.d_add hh hprod,he,p.d_mul hV hd]
  norm_num [Finset.sum_range_succ,hb1,hd1,hd0]

theorem pure_W_entries {Y T : R[X]} (hY : Centered Y 32) (ht : Centered T 12)
    (hV : g.Good (vOf Y T)) (hW : g.Good (wOf Y T)) (hL : g.Good (lOf Y T))
    (hl : p.d (lOf Y T) 1=0) :
    let V := vOf Y T
    let W := wOf Y T
    (-p.b W 0)+p.b T 2-p.b V 1=0 ∧
    -p.d W 0+p.d T 2-p.d V 1=0 ∧
    -p.d W 0*p.b V 1-p.b W 0*p.d V 1+p.d T 1-p.d V 0=0 := by
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  change g.Good V at hV
  change g.Good W at hW
  change g.Good L at hL
  change p.d L 1=0 at hl
  have hT : T=L+V*W := (modByMonic_add_div T V).symm
  have hv : Centered V 8 := v_top hY ht
  have hw : Centered W 4 := w_top hY ht
  have hL7 : L.natDegree≤7 := Nat.le_of_lt_succ (l_bound hY ht)
  have hv2 : p.b V 2=1 := by change p.fst (V.coeff 8)=1;rw [hv.top,p.fst_one]
  have hw1 : p.b W 1=1 := by change p.fst (W.coeff 4)=1;rw [hw.top,p.fst_one]
  have hvd := p.d_above hv.degree.le 2 (by decide)
  have hwd := p.d_above hw.degree.le 1 (by decide)
  have hwd' := p.d_above hw.degree.le 2 (by decide)
  have hwb := p.b_above hw.degree.le 2 (by decide)
  have hp := g.good_mul hV hW
  change -p.b W 0+p.b T 2-p.b V 1=0 ∧ -p.d W 0+p.d T 2-p.d V 1=0 ∧
    -p.d W 0*p.b V 1-p.b W 0*p.d V 1+p.d T 1-p.d V 0=0
  rw [hT,p.b_add hL hp,p.d_add hL hp,p.d_add hL hp,hl,p.b_above hL7 _ (by decide),
    p.d_above hL7 _ (by decide),p.b_mul hV hW,p.d_mul hV hW,p.d_mul hV hW]
  norm_num [Finset.sum_range_succ,hvd,hwd,hwd',hwb,hv2,hw1]
  ring

#print axioms b_above
#print axioms d_above
#print axioms pure_intercept_remainder
#print axioms pure_W_entries

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Column
