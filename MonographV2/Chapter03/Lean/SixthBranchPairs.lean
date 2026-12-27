import SixthBranchRows
import SixthPacketFirstShape
import SixthPacketDeepShape
import SixthPacketLeading
import SixthPacketEvaluation
import Mathlib.SetTheory.Cardinal.NatCard

/-! The actual terminal pairs over dual numbers. We use literal identities
of rational sparse rows, also valid in the square-zero algebra. -/
namespace MF25.ReflectionSixthPacket.Lift
open RatJet RatJet.Sixth RatJet.Sixth.Solution TrivSqZeroExt
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
variable {K : Type} [Field K] [CharZero K]

theorem labels_fixed {A : Type} (b : ℕ → A) (x : Column A) :
    pack b x ∘ pos = b ∘ pos := by
  funext i
  fin_cases i <;> rfl

omit [CharZero K] in
private theorem jet_add (x y a b : K) : jet x a + jet y b = jet (x+y) (a+b) := rfl
omit [CharZero K] in
private theorem jet_mul (x y a b : K) : jet x a * jet y b = jet (x*y) (x*b+a*y) := rfl
omit [Field K] [CharZero K] in
private theorem jet_snd (x y : K) : (jet x y).snd = y := rfl
private theorem jet_coeff (c : ℚ) :
    algebraMap ℚ (DualNumber K) c = jet (algebraMap ℚ K c) 0 := rfl

omit [CharZero K] in
private theorem two_columns {a b c d u v : K} (det : a*d-b*c≠0)
    (first : a*u+b*v=0) (second : c*u+d*v=0) : u=0 ∧ v=0 := by
  have hu : (a*d-b*c)*u=0 := by linear_combination d*first-b*second
  have hv : (a*d-b*c)*v=0 := by linear_combination a*second-c*first
  exact ⟨(mul_eq_zero.mp hu).resolve_left det,(mul_eq_zero.mp hv).resolve_left det⟩

theorem first_rigid (b : ℕ → K) (x : Column K)
    (det : firstJac (x 5) (x 10) (ell b) ≠ 0) : Rigid First.table b x := by
  intro v hv
  let y := test b x v
  have p : evalR 42 y First.last1=0 := hv.1
  have q : evalR 42 y First.last3=0 := hv.2
  rw [Form.literal y First.fP First.last1 (by decide +kernel)] at p
  rw [Form.literal y First.fQ First.last3 (by decide +kernel)] at q
  have e : y 5=jet (x 5) (v 5) := rfl
  have w : y 13=jet (x 10) (v 10) := rfl
  have l : y 10=jet (b 10) 0 := rfl
  have n : y 11=jet (b 11) 0 := rfl
  have p' := congrArg TrivSqZeroExt.snd p
  have q' := congrArg TrivSqZeroExt.snd q
  simp only [First.fP,First.fQ,First.lw,First.lForm,First.ee,First.ew,First.ww,Form.eval,
    e,w,l,n,jet_coeff,jet_mul,jet_add,jet_snd,snd_zero] at p' q'
  norm_num at p' q'
  unfold firstJac ell at det
  exact two_columns det (by linear_combination p') (by linear_combination q')

theorem deep_fixed (b : ℕ → K) (x : Column K) :
    evalR 42 (pack b x) Deep.value4 = evalR 42 b Deep.value4 := by
  rw [Deep.solved_value,Deep.solved_value]
  simp only [Deep.vForm,Form.eval]
  rfl

private theorem deep_const (b : ℕ → K) (x v : Column K) :
    Deep.vForm.eval (test b x v)=inl (evalR 42 b Deep.value4) := by
  let f := TrivSqZeroExt.inlAlgHom ℚ K K
  rw [Deep.solved_value]
  change _ = f (Deep.vForm.eval b)
  rw [Form.map_eval]
  simp only [Deep.vForm,Form.eval]
  rfl

theorem deep_rigid (b : ℕ → K) (x : Column K)
    (det : secondJac (x 5) (evalR 42 b Deep.value4) (ell b) ≠ 0) : Rigid Deep.table b x := by
  intro v hv
  let y := test b x v
  have p : evalR 42 y Deep.last1=0 := hv.1
  have q : evalR 42 y Deep.last3=0 := hv.2
  rw [Form.literal y Deep.fP Deep.last1 (by decide +kernel)] at p
  rw [Form.literal y Deep.fQ Deep.last3 (by decide +kernel)] at q
  have e : y 5=jet (x 5) (v 5) := rfl
  have w : y 13=jet (x 10) (v 10) := rfl
  have l : y 10=jet (b 10) 0 := rfl
  have n : y 11=jet (b 11) 0 := rfl
  have d : Deep.vForm.eval y = jet (evalR 42 b Deep.value4) 0 := deep_const b x v
  have p' := congrArg TrivSqZeroExt.snd p
  have q' := congrArg TrivSqZeroExt.snd q
  simp only [Deep.fP,Deep.fQ,Deep.fA,Deep.lw,Deep.lForm,Deep.ee,Form.eval,d,
    e,w,l,n,jet_coeff,jet_mul,jet_add,jet_snd,snd_zero] at p' q'
  norm_num at p' q'
  unfold secondJac a ell at det
  apply two_columns (a:=80*(2*x 5/3-7*evalR 42 b Deep.value4/5)*2/3-8*x 5/3)
    (b:=ell b) (c:=176*(2*x 5/3-7*evalR 42 b Deep.value4/5)*2/3-
      128*((2*x 5/3-7*evalR 42 b Deep.value4/5)+2*x 5/3)/3+28*x 5/3) (d:= -ell b)
  · unfold ell
    convert det using 1
    ring
  · unfold ell;linear_combination p'
  · unfold ell;linear_combination q'

theorem first_ready (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos)) (x : Column K)
    (h : First.table.rows (pack b x)) (hw : x 10 ≠ 0) :
    x 5 ≠ 0 ∧ x 4 ≠ 0 ∧ Rigid First.table b x := by
  obtain ⟨solved,p,q⟩ := (First.table_valid K _).mp h
  have labels : AlgebraicIndependent ℚ (pack b x ∘ pos) := by rw [labels_fixed];exact hb
  obtain ⟨he,hV,det⟩ := First.transverse (pack b x) labels p q hw
  have eq : x 4 = evalR 42 (pack b x) First.value4 := solved 4 (by decide)
  exact ⟨he,eq.trans_ne hV,first_rigid b x det⟩

theorem deep_ready (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos)) (x : Column K)
    (h : Deep.table.rows (pack b x)) :
    x 5 ≠ 0 ∧ x 10 ≠ 0 ∧ x 4 ≠ 0 ∧ Rigid Deep.table b x := by
  obtain ⟨solved,p,q⟩ := (Deep.table_valid K _).mp h
  have labels : AlgebraicIndependent ℚ (pack b x ∘ pos) := by rw [labels_fixed];exact hb
  obtain ⟨he,hw,hV,det⟩ := Deep.transverse (pack b x) labels p q
  have eq : x 4 = evalR 42 (pack b x) Deep.value4 := solved 4 (by decide)
  rw [deep_fixed] at det
  exact ⟨he,hw,eq.trans_ne hV,deep_rigid b x det⟩

theorem first_lift (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    (p : Family K) (hp : Specializes p First.table b) (x : Column K)
    (h : First.table.rows (pack b x)) (hw : x 10≠0) :
    ∃! z : Column K⟦X⟧, (∀ i, PowerSeries.constantCoeff (z i)=x i) ∧
      ∀ i, MvPolynomial.eval z (p i)=0 :=
  unique_rows hp (First.table_valid _) h (first_ready b hb x h hw).2.2

theorem deep_lift (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    (p : Family K) (hp : Specializes p Deep.table b) (x : Column K)
    (h : Deep.table.rows (pack b x)) :
    ∃! z : Column K⟦X⟧, (∀ i, PowerSeries.constantCoeff (z i)=x i) ∧
      ∀ i, MvPolynomial.eval z (p i)=0 :=
  unique_rows hp (Deep.table_valid _) h (deep_ready b hb x h).2.2.2

#print axioms first_rigid
#print axioms deep_rigid
#print axioms first_ready
#print axioms deep_ready
#print axioms first_lift
#print axioms deep_lift
end
end MF25.ReflectionSixthPacket.Lift

/-! Both leading rows are now used on the whole scheme of solutions to
the eleven lifted equations. The first chart requires a nonzero side
residue. In the deep chart this is forced by the equations. -/
namespace MF25.ReflectionSixthPacket.Lift
open RatJet RatJet.Sixth RatJet.Sixth.Solution TrivSqZeroExt
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

variable {K : Type} [Field K] [CharZero K]
def residue (z : Column K⟦X⟧) : Column K := PowerSeries.constantCoeff ∘ z

def solved (p : Family K) (z : Column K⟦X⟧) := ∀ i, MvPolynomial.eval z (p i)=0

abbrev Shallow (p : Family K) := {z : Column K⟦X⟧ // solved p z ∧ residue z 10≠0}
abbrev Inner (p : Family K) := {z : Column K⟦X⟧ // solved p z}

omit [CharZero K] in
private theorem mapped_eval (z : Column K⟦X⟧) (P : MvPolynomial (Fin 11) K⟦X⟧) :
    PowerSeries.constantCoeff (MvPolynomial.eval z P) =
      MvPolynomial.eval₂Hom PowerSeries.constantCoeff (residue z) P := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.eval_C,MvPolynomial.eval₂Hom_C]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,MvPolynomial.eval_X,map_mul,MvPolynomial.eval₂Hom_X',hp]
    rfl

theorem Specializes.residue_rows {p : Family K} {D : Data} {b : ℕ → K}
    (hp : Specializes p D b) {z : Column K⟦X⟧} (hz : solved p z) :
    D.rows (pack b (residue z)) := by
  intro i
  have e := hp.eval (RingHom.id K) (residue z) i
  change MvPolynomial.eval₂Hom PowerSeries.constantCoeff (residue z) (p i) =
    evalR 42 (pack b (residue z)) (D.row i) at e
  rw [←e,←mapped_eval,hz,map_zero]

theorem unique_shallow (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    {p : Family K} (hp : Specializes p First.table b)
    (x y : Shallow p) (eq : residue x.val = residue y.val) : x=y := by
  have lift := first_lift b hb p hp _ (hp.residue_rows x.property.1) x.property.2
  exact Subtype.ext (lift.unique ⟨fun _ => rfl,x.property.1⟩
    ⟨fun i => congrFun eq.symm i,y.property.1⟩)

theorem unique_inner (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    {p : Family K} (hp : Specializes p Deep.table b)
    (x y : Inner p) (eq : residue x.val = residue y.val) : x=y := by
  have lift := deep_lift b hb p hp _ (hp.residue_rows x.property)
  exact Subtype.ext (lift.unique ⟨fun _ => rfl,x.property⟩
    ⟨fun i => congrFun eq.symm i,y.property⟩)

def shallowEquiv (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    {p : Family K} (hp : Specializes p First.table b) :
    Shallow p ≃ OpenSolutions First.table b := by
  let f : Shallow p → OpenSolutions First.table b := fun z =>
    ⟨⟨pack b (residue z.val),pack_fixed _ _,hp.residue_rows z.property.1⟩,z.property.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have e : take (pack b (residue x.val)) = take (pack b (residue y.val)) :=
      congrArg (fun v : OpenSolutions First.table b => take v.val.val) h
    rw [take_pack,take_pack] at e
    exact unique_shallow b hb hp x y e
  · rintro ⟨⟨z,hf,hz⟩,hw⟩
    have start : First.table.rows (pack b (take z)) := by rw [pack_take hf];exact hz
    obtain ⟨s,⟨hs,hp'⟩,_⟩ := first_lift b hb p hp _ start hw
    have e : residue s = take z := funext hs
    refine ⟨⟨s,hp',by rw [e];exact hw⟩,Subtype.ext (Subtype.ext ?_)⟩
    change pack b (residue s) = z
    rw [e,pack_take hf]

def innerEquiv (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    {p : Family K} (hp : Specializes p Deep.table b) :
    Inner p ≃ Deep.table.Solutions b := by
  let f : Inner p → Deep.table.Solutions b := fun z =>
    ⟨pack b (residue z.val),pack_fixed _ _,hp.residue_rows z.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    have e : take (pack b (residue x.val)) = take (pack b (residue y.val)) :=
      congrArg (fun v : Deep.table.Solutions b => take v.val) h
    rw [take_pack,take_pack] at e
    exact unique_inner b hb hp x y e
  · rintro ⟨z,hf,hz⟩
    have start : Deep.table.rows (pack b (take z)) := by rw [pack_take hf];exact hz
    obtain ⟨s,⟨hs,hp'⟩,_⟩ := deep_lift b hb p hp _ start
    have e : residue s = take z := funext hs
    refine ⟨⟨s,hp'⟩,Subtype.ext ?_⟩
    change pack b (residue s) = z
    rw [e,pack_take hf]

theorem two_each (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    {p q : Family K} (hp : Specializes p First.table b) (hq : Specializes q Deep.table b) :
    Nat.card (Shallow p) = 2 ∧ Nat.card (Inner q) = 2 :=
  ⟨(Nat.card_congr (shallowEquiv b hb hp)).trans (first_leading_count b hb),
    (Nat.card_congr (innerEquiv b hb hq)).trans (deep_leading_count b hb)⟩

#print axioms Specializes.residue_rows
#print axioms unique_shallow
#print axioms unique_inner
#print axioms shallowEquiv
#print axioms innerEquiv
#print axioms two_each
end
end MF25.ReflectionSixthPacket.Lift

/-! The two roots on each chart have distinct side residues. -/
namespace MF25.ReflectionSixthPacket.Lift
open RatJet RatJet.Sixth RatJet.Sixth.Solution
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 21000

variable {K : Type} [Field K] [CharZero K]
private theorem pair_eq (D : Data) (valid : D.valid K) (b : ℕ → K) {x y : Column K}
    (hx : D.rows (pack b x)) (hy : D.rows (pack b y))
    (he : x 5=y 5) (hw : x 10=y 10) : x=y := by
  let s : D.Solutions b := ⟨pack b x,pack_fixed _ _,hx⟩
  let t : D.Solutions b := ⟨pack b y,pack_fixed _ _,hy⟩
  have eq : s=t := by
    apply (D.eliminate b valid).injective
    apply Subtype.ext
    change (x 5,x 10)=(y 5,y 10)
    rw [he,hw]
  have out : take (pack b x)=take (pack b y) :=
    congrArg (fun z : D.Solutions b => take z.val) eq
  simpa only [take_pack] using out

private theorem first_side (b : ℕ → K) {x : Column K}
    (hx : First.table.rows (pack b x)) (hw : x 10≠0) :
    P (x 5) (x 10) (ell b)=0 ∧ Q (x 5) (x 10) (ell b)=0 ∧ x 10 ≠ 0 := by
  obtain ⟨_,hp,hq⟩ := (First.table_valid K _).mp hx
  change evalR 42 (pack b x) First.last1=0 at hp
  change evalR 42 (pack b x) First.last3=0 at hq
  rw [First.lastP] at hp
  rw [First.lastQ] at hq
  exact ⟨hp,hq,hw⟩

private theorem deep_side (b : ℕ → K) {x : Column K}
    (hx : Deep.table.rows (pack b x)) :
    P' (a (x 5) (evalR 42 b Deep.value4)) (x 5) (x 10) (ell b)=0 ∧
    Q' (a (x 5) (evalR 42 b Deep.value4)) (x 5) (x 10) (ell b)=0 := by
  obtain ⟨_,hp,hq⟩ := (Deep.table_valid K _).mp hx
  change evalR 42 (pack b x) Deep.last1=0 at hp
  change evalR 42 (pack b x) Deep.last3=0 at hq
  rw [Deep.lastP,deep_fixed] at hp
  rw [Deep.lastQ,deep_fixed] at hq
  exact ⟨hp,hq⟩

theorem first_separated (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    {p : Family K} (hp : Specializes p First.table b) :
    Function.Injective (fun z : Shallow p => residue z.val 10) := by
  intro s t hw
  have hs := hp.residue_rows s.property.1
  have ht := hp.residue_rows t.property.1
  apply unique_shallow b hb hp
  refine pair_eq First.table (First.table_valid K) b hs ht ?_ hw
  have L := ell_ne b hb
  have cross : -24200 * ell b / 29 ≠ 33800 * ell b / 51 := by
    intro h
    apply mul_ne_zero (by norm_num : (-24200/29-33800/51:K)≠0) L
    linear_combination h
  rcases (first_complete L).mp (first_side b hs s.property.2) with ⟨e,w⟩|⟨e,w⟩ <;>
    rcases (first_complete L).mp (first_side b ht t.property.2) with ⟨f,v⟩|⟨f,v⟩
  · exact e.trans f.symm
  · exact (cross (w.symm.trans (hw.trans v))).elim
  · exact (cross (v.symm.trans (hw.symm.trans w))).elim
  · exact e.trans f.symm

theorem deep_separated (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    {p : Family K} (hp : Specializes p Deep.table b) :
    Function.Injective (fun z : Inner p => residue z.val 10) := by
  intro s t hw
  have hs := hp.residue_rows s.property
  have ht := hp.residue_rows t.property
  apply unique_inner b hb hp
  refine pair_eq Deep.table (Deep.table_valid K) b hs ht ?_ hw
  have L := ell_ne b hb
  let V := evalR 42 b Deep.value4
  have nv : V≠0 := Deep.value_generic b hb
  have cross : 19992*V^2/(4225*ell b) ≠ -11368*V^2/(3025*ell b) := by
    intro h
    have he := (div_eq_div_iff (mul_ne_zero (by norm_num : (4225:K)≠0) L)
      (mul_ne_zero (by norm_num : (3025:K)≠0) L)).mp h
    apply mul_ne_zero (mul_ne_zero (by norm_num : (19992*3025+11368*4225:K)≠0)
      (pow_ne_zero 2 nv)) L
    linear_combination he
  rcases (second_complete L).mp (deep_side b hs) with ⟨e,w⟩|⟨e,w⟩ <;>
    rcases (second_complete L).mp (deep_side b ht) with ⟨f,v⟩|⟨f,v⟩
  · exact e.trans f.symm
  · exact (cross (w.symm.trans (hw.trans v))).elim
  · exact (cross (v.symm.trans (hw.symm.trans w))).elim
  · exact e.trans f.symm

#print axioms first_separated
#print axioms deep_separated
end
end MF25.ReflectionSixthPacket.Lift

/-! The two weight charts, with a single enumeration by Fin 4. Each chart
keeps all eleven lifted coordinates. The twelfth column u stores the
cleared numerator. Its Laurent decoding is performed only on actual
nonvanishing points. -/
namespace MF25.ReflectionSixthPacket.Lift
open RatJet RatJet.Sixth Chart PowerSeries
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
variable {K : Type} [Field K] [CharZero K]

structure Charts (K : Type) [Field K] [CharZero K] where
  b : ℕ → K
  independent : AlgebraicIndependent ℚ (b ∘ pos)
  first : Family K
  deep : Family K
  firstInit : Specializes first First.table b
  deepInit : Specializes deep Deep.table b

namespace Charts

variable (s : Charts K)

def outerIndex : Fin 2 ≃ Shallow s.first := by
  have h := (two_each s.b s.independent s.firstInit s.deepInit).1
  let _ : Finite (Shallow s.first) := Nat.finite_of_card_ne_zero (by rw [h];decide)
  exact (Finite.equivFinOfCardEq h).symm

def innerIndex : Fin 2 ≃ Inner s.deep := by
  have h := (two_each s.b s.independent s.firstInit s.deepInit).2
  let _ : Finite (Inner s.deep) := Nat.finite_of_card_ne_zero (by rw [h];decide)
  exact (Finite.equivFinOfCardEq h).symm

def curve (i : Fin 4) : Column (K⟦X⟧) :=
  if hi : i.val<2 then (s.outerIndex ⟨i.val,hi⟩).val
  else (s.innerIndex ⟨i.val-2,by omega⟩).val

theorem first_curves (i : Fin 4) (hi : i.val<2) :
    solved s.first (s.curve i) ∧ residue (s.curve i) 10≠0 := by
  rw [curve,dite_eq_left hi]
  exact (s.outerIndex _).property

theorem deep_curves (i : Fin 4) (hi : 2 ≤ i.val) :
    solved s.deep (s.curve i) := by
  rw [curve,dite_eq_right (by omega)]
  exact (s.innerIndex _).property

theorem covers_first (z : Shallow s.first) :
    ∃ i : Fin 4, i.val<2 ∧ s.curve i=z.val := by
  obtain ⟨j,rfl⟩ := s.outerIndex.surjective z
  refine ⟨⟨j.val,by omega⟩,j.isLt,?_⟩
  rw [curve,dite_eq_left j.isLt]

theorem covers_deep (z : Inner s.deep) :
    ∃ i : Fin 4, 2 ≤ i.val ∧ s.curve i=z.val := by
  obtain ⟨j,rfl⟩ := s.innerIndex.surjective z
  let i : Fin 4 := ⟨j.val+2,by omega⟩
  have hi : 2 ≤ i.val := by unfold i;dsimp;omega
  refine ⟨i,hi,?_⟩
  rw [curve,dite_eq_right (by omega)]
  exact congrArg (fun k => (s.innerIndex k).val) (Fin.ext (Nat.add_sub_cancel j.val 2))

theorem nonzero (i : Fin 4) :
    residue (s.curve i) 5≠0 ∧ residue (s.curve i) 10≠0 ∧ residue (s.curve i) 4≠0 := by
  by_cases hi : i.val<2
  · obtain ⟨h,hw⟩ := s.first_curves i hi
    obtain ⟨e,V,_⟩ := first_ready s.b s.independent _ (s.firstInit.residue_rows h) hw
    exact ⟨e,hw,V⟩
  · obtain ⟨e,w,V,_⟩ := deep_ready s.b s.independent _
      (s.deepInit.residue_rows (s.deep_curves i (by omega)))
    exact ⟨e,w,V⟩

theorem distinct (i j : Fin 4) (orders : wOrder i = wOrder j)
    (eq : residue (s.curve i) 10 = residue (s.curve j) 10) : i=j := by
  unfold wOrder at orders
  by_cases hi : i.val<2
  · have hj : j.val<2 := by split_ifs at orders <;> omega
    rw [curve,curve,dite_eq_left hi,dite_eq_left hj] at eq
    have index := s.outerIndex.injective (first_separated s.b s.independent s.firstInit eq)
    exact Fin.ext (congrArg (@Fin.val 2) index)
  · have hj : ¬ j.val<2 := by split_ifs at orders <;> omega
    rw [curve,curve,dite_eq_right hi,dite_eq_right hj] at eq
    have index := s.innerIndex.injective (deep_separated s.b s.independent s.deepInit eq)
    have z : i.val-2=j.val-2 := congrArg (@Fin.val 2) index
    exact Fin.ext (by omega)

def shift (i : Fin 4) (d : K) (r : K⟦X⟧) :=
  if i.val<2 then X*r else X*C d + X^4*r

def ePower (i : Fin 4) : ℕ := if i.val<2 then 1 else 4

def normalized (U : Fin 4 → K⟦X⟧) (i : Fin 4) : Normal (K⟦X⟧) :=
  let x := s.curve i
  ⟨shift i (3*s.b 10/8) (x 0),X^ePower i*x 1,X^2*x 2,X^4*x 4,
    X^ePower i*x 5,shift i (s.b 10/16) (x 6),U i,X^3*x 8,
    X^2*x 3,X^2*x 9,X^ePower i*x 7,X^wOrder i*x 10⟩

def parameter (v : K) (i : Fin 4) : K⟦X⟧ :=
  X^branchOrder i * ((s.curve i 10)^2*s.curve i 4) * C ((v^2)⁻¹)

theorem relation (U : Fin 4 → K⟦X⟧) {v : K} (hv : v≠0) (i : Fin 4) :
    s.parameter v i * X^3 * C v^2 =
      (s.normalized U i).w^2 * (s.normalized U i).V := by
  have power : branchOrder i+3=2*wOrder i+4 := by unfold branchOrder;omega
  have cancel : C ((v^2)⁻¹)*C v^2=(1 : K⟦X⟧) := by
    rw [←map_pow,←map_mul,inv_mul_cancel₀ (pow_ne_zero 2 hv),map_one]
  let x := s.curve i
  calc
    _ = X^(branchOrder i+3)*(x 10^2*x 4)*(C ((v^2)⁻¹)*C v^2) := by
          unfold parameter x
          rw [pow_add]
          ring
    _ = (X^wOrder i*x 10)^2*(X^4*x 4) := by
          rw [cancel,mul_one,power,pow_add,mul_comm 2 (wOrder i),pow_mul]
          ring
    _ = _ := rfl

def packet (v : K) (hv : v≠0) (U : Fin 4 → K⟦X⟧) : Branches K where
  v := v
  hv := hv
  row := s.normalized U
  W := fun i => s.curve i 10
  T := s.parameter v
  orders := fun _ => rfl
  unit := fun i => (s.nonzero i).2.1
  distinct := s.distinct
  vOrder := fun i => ⟨s.curve i 4,rfl,(s.nonzero i).2.2⟩
  eOrder := fun i => ⟨s.curve i 5,rfl,(s.nonzero i).1⟩
  relation := s.relation U hv

def Vanishes (x : Normal (K⟦X⟧)) :=
  constantCoeff x.a=0 ∧ constantCoeff x.b=0 ∧ constantCoeff x.d=0 ∧
  constantCoeff x.s=0 ∧ constantCoeff x.V=0 ∧ constantCoeff x.e=0 ∧
  constantCoeff x.t=0 ∧ constantCoeff x.p=0 ∧ constantCoeff x.c=0 ∧
  constantCoeff x.r=0 ∧ constantCoeff x.w=0

theorem centered (U : Fin 4 → K⟦X⟧) (i : Fin 4) : Vanishes (s.normalized U i) := by
  by_cases hi : i.val<2 <;> simp [Vanishes,normalized,shift,ePower,wOrder,hi]

#print axioms nonzero
#print axioms distinct
#print axioms covers_first
#print axioms covers_deep
#print axioms relation
#print axioms packet
#print axioms centered
end Charts
end
end MF25.ReflectionSixthPacket.Lift

/-! All higher-order terms are free. This makes the lifting theorem
applicable to higher rows without any Jacobian or branch hypotheses. -/
namespace MF25.ReflectionSixthPacket.Lift
open RatJet RatJet.Sixth RatJet.Sixth.Solution
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
variable {K : Type} [Field K] [CharZero K]

def deform (D : Data) (b : ℕ → K) (tail : Family K) : Family K := fun i =>
  MvPolynomial.map PowerSeries.C (initial b (D.row i)) +
    MvPolynomial.C PowerSeries.X * tail i

theorem deform_initial (D : Data) (b : ℕ → K) (tail : Family K) :
    Specializes (deform D b tail) D b := by
  have comp : (PowerSeries.constantCoeff (R:=K)).comp PowerSeries.C = RingHom.id K := by
    ext z
    exact PowerSeries.constantCoeff_C z
  intro i
  rw [deform,map_add,map_mul,MvPolynomial.map_C,PowerSeries.constantCoeff_X,map_zero,
      zero_mul,add_zero,MvPolynomial.map_map,comp,MvPolynomial.map_id]

def charts (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    (f g : Family K) : Charts K where
  b := b
  independent := hb
  first := deform First.table b f
  deep := deform Deep.table b g
  firstInit := deform_initial _ _ _
  deepInit := deform_initial _ _ _

theorem exact_two_pairs (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    (f g : Family K) :
    Nat.card (Shallow (deform First.table b f))=2 ∧
    Nat.card (Inner (deform Deep.table b g))=2 :=
  two_each b hb (deform_initial _ _ _) (deform_initial _ _ _)

theorem exact_curves (b : ℕ → K) (hb : AlgebraicIndependent ℚ (b ∘ pos))
    (f g : Family K) :
    ∃ x : Fin 4 → Column (K⟦X⟧),
      (∀ i : Fin 4, i.val<2 → solved (deform First.table b f) (x i)) ∧
      (∀ i : Fin 4, 2 ≤ i.val → solved (deform Deep.table b g) (x i)) ∧
      (∀ i, residue (x i) 5≠0 ∧ residue (x i) 10≠0 ∧ residue (x i) 4≠0) ∧
      (∀ i j, wOrder i=wOrder j → residue (x i) 10=residue (x j) 10 → i=j) ∧
      (∀ z : Shallow (deform First.table b f), ∃ i : Fin 4, i.val<2 ∧ x i=z.val) ∧
      (∀ z : Inner (deform Deep.table b g), ∃ i : Fin 4, 2 ≤ i.val ∧ x i=z.val) := by
  let d := charts b hb f g
  exact ⟨d.curve,fun i h => (d.first_curves i h).1,d.deep_curves,d.nonzero,d.distinct,
    d.covers_first,d.covers_deep⟩

#print axioms deform_initial
#print axioms exact_two_pairs
#print axioms exact_curves
end
end MF25.ReflectionSixthPacket.Lift
