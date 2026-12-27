import SecondPoleLinkPeakDirectionLayer
import SecondPoleLinkPeakDirectionRoot

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_one ground_small poleDiv hasPole pole_pivot pole_bounds)

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

def Bounded (V : Valuation K Γ) (z : Fin 11 → K) :=
  ∀ i : Fin 11, i≠4 → i≠6 → V (z i)≤1

def picture (V : Valuation K Γ) (z : Fin 11 → K) :=
  ground V ∘ clearVec (poleDiv V (z 4)) (poleDiv V (z 6)) z

theorem picture_at {V : Valuation K Γ} (z : Fin 11 → K) (i : Fin 11)
    (a : i≠4) (b : i≠6) : picture V z i=ground V (z i) := by
  fin_cases i <;> first | rfl | exact (a rfl).elim | exact (b rfl).elim

theorem picture_u {V : Valuation K Γ} (z : Fin 11 → K) :
    picture V z 4=if hasPole V (z 4) then 1 else ground V (z 4) := by
  change ground V (poleDiv V (z 4)*z 4)=_
  rw [pole_pivot]
  cases hasPole V (z 4) <;> simp [ground_one]

theorem picture_c {V : Valuation K Γ} (z : Fin 11 → K) :
    picture V z 6=if hasPole V (z 6) then 1 else ground V (z 6) := by
  change ground V (poleDiv V (z 6)*z 6)=_
  rw [pole_pivot]
  cases hasPole V (z 6) <;> simp [ground_one]

theorem reduce_zero (V : Valuation K Γ) (R S U C : K) (z : Fin 11 → K)
    (hR : V R≤1) (hS : V S≤1) (hU : V U≤1) (hC : V C≤1)
    (hz : ∀ i,V (z i)≤1) (j : Fin 11) (h : clearedRow R S U C z j=0) :
    clearedRow (ground V R) (ground V S) (ground V U) (ground V C) (ground V ∘ z) j=0 := by
  let A := V.valuationSubring
  let t : Fin 11 → A := fun i => ⟨z i,hz i⟩
  let a : A := ⟨R,hR⟩
  let b : A := ⟨S,hS⟩
  let u : A := ⟨U,hU⟩
  let c : A := ⟨C,hC⟩
  have e : clearedRow a b u c t j=0 := by
    apply A.subtype_injective
    rw [clearedRow_map,map_zero]
    exact h
  have l : ground V ∘ z=residue A ∘ t := funext fun i => ground_lift V (t i)
  rw [l,show ground V R=residue A a from ground_lift V a,
    show ground V S=residue A b from ground_lift V b,
    show ground V U=residue A u from ground_lift V u,
    show ground V C=residue A c from ground_lift V c,
    ←clearedRow_map,e,map_zero]

theorem principal (V : Valuation K Γ) (R S : K) (z : Fin 11 → K) (h s : Bool)
    (hR : V R≤1) (hS : V S≤1) (hr : ground V R=bit h) (hs : ground V S=bit s)
    (b : Bounded V z) (eq : ∀ j,liftRow R S z j=0) :
    ∀ j,evalTerms (face ⟨h,s,hasPole V (z 4),hasPole V (z 6)⟩ j) (picture V z)=0 := by
  let U := poleDiv V (z 4)
  let C := poleDiv V (z 6)
  obtain ⟨hu,uu,ur⟩ := pole_bounds V (z 4)
  obtain ⟨hc,cc,cr⟩ := pole_bounds V (z 6)
  have full (i : Fin 11) : V (clearVec U C z i)≤1 := by
    fin_cases i
    · exact b 0 (by decide) (by decide)
    · exact b 1 (by decide) (by decide)
    · exact b 2 (by decide) (by decide)
    · exact b 3 (by decide) (by decide)
    · exact uu
    · exact b 5 (by decide) (by decide)
    · exact cc
    · exact b 7 (by decide) (by decide)
    · exact b 8 (by decide) (by decide)
    · exact b 9 (by decide) (by decide)
    · exact b 10 (by decide) (by decide)
  intro j
  have x := reduce_zero V R S U C _ hR hS hu hc full j
    (by rw [clear_eq,eq j,mul_zero])
  unfold U C at x
  rw [hr,hs,ur,cr] at x
  rw [face_eq]
  exact x

#print axioms picture_at
#print axioms picture_u
#print axioms picture_c
#print axioms reduce_zero
#print axioms principal

#print axioms Bounded
#print axioms picture
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- The choices of secondary-scale pivot and of nonzero odd direction are
independent. No square-root is required at either of these last two steps. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open MultiplicationBudget.BReflection.Balanced (ground ground_one ground_small hasPole)
open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {a δ τ : K} {x : Fin 11→K} {k : Fin 6}

def mid (a : K) (x : Fin 11→K) : Fin 3→K := ![a,x 2,x 5]
def top (x : Fin 11→K) : Fin 3→K := ![x 0,x 1,x 3]
def odd (x : Fin 11→K) : Fin 4→K := ![x 7,x 8,x 9,x 10]

structure Axis {n : ℕ} (V : Valuation K Γ) (u : Fin n→K) (i : Fin n) : Prop where
  one : u i=1
  prior : ∀ j,j < i → V (u j)<1

theorem select {n : ℕ} (V : Valuation K Γ) (u : Fin n→K) (nz : ∃ i,u i≠0) :
    ∃ i : Fin n, u i≠0 ∧ (∀ j,V (u j/u i)≤1) ∧ Axis V (fun j=>u j/u i) i := by
  obtain ⟨d,hd,m,f⟩ := positive_weight_max_first (fun _ : Fin n=>1)
    (by simp) (fun i=>V (u i)) (by obtain ⟨i,e⟩ := nz; exact ⟨i,(map_ne_zero V).mpr e⟩)
  have p : 0<V (u d) := pos_of_ne_zero hd
  refine ⟨d,(map_ne_zero V).mp hd,?_,div_self ((map_ne_zero V).mp hd),?_⟩
  · intro j
    rw [map_div₀,div_le_one₀ p]
    simpa only [pow_one] using m j
  intro j hj
  rw [map_div₀,div_lt_one₀ p]
  simpa only [pow_one] using f j hj

def topChoice (V : Valuation K Γ) (l : K) (z : Fin 11→K) : Option (Fin 3)→Prop
  | none => l=1
  | some j => V l<1 ∧ Axis V (top z) j

structure Chart (V : Valuation K Γ) (A L : K) (z : Fin 11→K) (i : Fin 3)
    (j : Option (Fin 3)) (o : Fin 4) : Prop where
  a0 : A≠0
  l0 : L≠0
  midBound : ∀ t,V (mid A z t)≤1
  bound : Bounded V z
  md : Axis V (mid A z) i
  tp : topChoice V L z j
  od : Axis V (odd z) o
  eq : ∀ t,liftRow A L z t=0
  tests : Tests V (L*A^2) (z 0) (z 2/(A*z 1))

inductive Sector : Prop where
  | atChart {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
      (V : Valuation K Γ) (hc : CharP (ResidueField V.valuationSubring) 31)
      (A L : K) (z : Fin 11→K) (i : Fin 3) (j : Option (Fin 3)) (o : Fin 4)
      (h : Chart V A L z i j o) : Sector

theorem top_div (δ τ : K) (v : Fin 11→K) : top (divide δ τ v)=top v := rfl
theorem mid_div (a δ τ : K) (v : Fin 11→K) :
    mid (a/δ) (divide δ τ v)=(fun i=>mid a v i/δ) := by
  funext i
  fin_cases i <;> rfl
theorem odd_div (δ τ : K) (v : Fin 11→K) :
    odd (divide δ τ v)=(fun i=>conjugate δ v i/τ) := by
  funext i
  fin_cases i <;> rfl

theorem divide_tests (h : Physical V a x k) (nd : δ≠0) (τ : K) :
    let q := divide δ τ x
    Tests V (δ^2*(a/δ)^2) (q 0) (q 2/(a/δ*q 1)) := by
  change Tests V (δ^2*(a/δ)^2) (x 0) ((x 2/δ)/(a/δ*x 1))
  rw [show δ^2*(a/δ)^2=a^2 by field_simp,div_eq_mul_inv (x 2),div_eq_mul_inv a,
    mul_comm (x 2) δ⁻¹,mul_comm a δ⁻¹,mul_assoc δ⁻¹,
    mul_div_mul_left _ _ (inv_ne_zero nd)]
  exact h.tests

#print axioms mid
#print axioms top
#print axioms odd
#print axioms select
#print axioms topChoice
#print axioms top_div
#print axioms mid_div
#print axioms odd_div
#print axioms divide_tests

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {a δ : K} {x : Fin 11→K} {k : Fin 6}

theorem Physical.complete [CharZero K] (p : Physical V a x k)
    (hc : CharP (ResidueField V.valuationSubring) 31)
    (nd : δ≠0) {i : Fin 3} {j : Option (Fin 3)}
    (bound : ∀ t,V (mid a x t/δ)≤1)
    (md : Axis V (fun t=>mid a x t/δ) i)
    (tp : topChoice V (δ^2) x j) : Sector := by
  have live : ∃ u,conjugate δ x u≠0 := by
    rcases p.live with h|h|h
    · exact ⟨0,mul_ne_zero (pow_ne_zero _ nd) h⟩
    · exact ⟨1,h⟩
    exact ⟨2,h⟩
  obtain ⟨o,nt,bo,od⟩ := select V (conjugate δ x) live
  let τ := conjugate δ x o
  refine .atChart V hc (a/δ) (δ^2) (divide δ τ x) i j o
    ⟨div_ne_zero p.nz nd,pow_ne_zero 2 nd,?_,?_,?_,?_,?_,
      divided _ nd nt p.eq,divide_tests p nd τ⟩
  · rw [mid_div]
    exact bound
  · intro q u c
    fin_cases q
    · exact p.bound 3
    · exact p.bound 4
    · exact bound 1
    · exact p.bound 5
    · exact (u rfl).elim
    · exact bound 2
    · exact (c rfl).elim
    · exact bo 0
    · exact bo 1
    · exact bo 2
    exact bo 3
  · rw [mid_div]
    exact md
  · cases j with
    | none => exact tp
    | some l => exact ⟨tp.1,by rw [top_div]; exact tp.2⟩
  rw [odd_div]
  exact od

def mainSlot (i : Fin 3) : Fin 6 := ⟨i.val,by omega⟩
def topSlot (i : Fin 3) : Fin 6 := ⟨3+i.val,by omega⟩

omit [Field K] in
theorem main_band (a : K) (x : Fin 11→K) (i : Fin 3) :
    band a x (mainSlot i)=mid a x i := by fin_cases i <;> rfl
omit [Field K] in
theorem top_band (a : K) (x : Fin 11→K) (i : Fin 3) :
    band a x (topSlot i)=top x i := by fin_cases i <;> rfl

theorem Physical.separate [CharZero K] (p : Physical V a x k)
    (hc : CharP (ResidueField V.valuationSubring) 31) : Sector := by
  by_cases e : k.val<3
  · let i : Fin 3 := ⟨k.val,e⟩
    have he : mainSlot i=k := Fin.ext rfl
    refine p.complete hc (δ:=1) one_ne_zero (i:=i) (j:=none) ?_ ⟨?_,?_⟩ (one_pow _)
    · intro t
      rw [div_one,←main_band a]
      exact p.bound _
    · rw [div_one,←main_band a,he,p.one]
    intro t ht
    rw [div_one,←main_band a]
    apply p.small
    exact ht
  let l : Fin 3 := ⟨k.val-3,by omega⟩
  have he : topSlot l=k := Fin.ext (by dsimp [l,topSlot];omega)
  obtain ⟨i,nd,b,m⟩ := select V (mid a x) ⟨0,p.nz⟩
  refine p.complete hc nd b m (j:=some l) ⟨?_,?_,?_⟩
  · have q : V (mid a x i)<1 := by
      rw [←main_band a]
      exact p.small _ (by change i.val<k.val;omega)
    rw [pow_two,map_mul]
    exact (mul_le_of_le_one_right zero_le q.le).trans_lt q
  · rw [←top_band a,he,p.one]
  intro t ht
  rw [←top_band a]
  apply p.small
  change 3+t.val<k.val
  change t.val<k.val-3 at ht
  omega

theorem Place.separate (h : Place) : Sector := by
  obtain ⟨V,hc,a,x,k,p⟩ := h
  exact p.separate hc

#print axioms Physical.complete
#print axioms mainSlot
#print axioms topSlot
#print axioms main_band
#print axioms top_band
#print axioms Physical.separate
#print axioms Place.separate

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- The leading unit of each block and the required preceding residues. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open MultiplicationBudget.BReflection.Balanced (ground ground_one ground_small hasPole)
open IsLocalRing

inductive Pin where
 | free
 | zero
 | one
 deriving DecidableEq

def Pin.admits {K : Type} [Zero K] [One K] (p : Pin) (x : K) : Prop :=
  match p with
  | .free => True
  | .zero => x=0
  | .one => x=1

def hit {n : ℕ} (i j : Fin n) : Pin :=
  if j < i then .zero else if j=i then .one else .free

def fixed (t : Option (Fin 3)) (j : Fin 3) : Pin :=
  if t=some j then .one else .free

structure Key where
  i : Fin 3
  t : Option (Fin 3)
  u : Bool
  c : Bool
  o : Fin 4
  deriving DecidableEq

def Key.mode (d : Key) : Mode := ⟨decide (d.i≠0),d.t.isSome,d.u,d.c⟩

def pins (d : Key) : Fin 11→Pin :=
  ![fixed d.t 0,fixed d.t 1,hit d.i 1,fixed d.t 2,if d.u then .one else .free,
    hit d.i 2,if d.c then .one else .free,hit d.o 0,hit d.o 1,hit d.o 2,hit d.o 3]

structure Marked {K : Type} [CommRing K] (d : Key) (x : Fin 11→K) : Prop where
  place : ∀ j,(pins d j).admits (x j)
  system : ∀ j,evalTerms (face d.mode j) x=0

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {A L : K} {z : Fin 11→K}
    {i : Fin 3} {t : Option (Fin 3)} {o : Fin 4}

theorem Axis.mark {n : ℕ} {x : Fin n→K} {j : Fin n} (h : Axis V x j) (k : Fin n) :
    (hit j k).admits (ground V (x k)) := by
  unfold hit
  split
  · exact ground_small V (h.prior _ ‹_›)
  split
  · subst k
    rw [h.one,ground_one]
    rfl
  trivial

theorem Chart.top_mark (p : Chart V A L z i t o) (k : Fin 3) :
    (fixed t k).admits (ground V (top z k)) := by
  unfold fixed
  split
  · subst t
    rw [p.tp.2.one,ground_one]
    rfl
  trivial

theorem Chart.initial (p : Chart V A L z i t o) :
    ∀ j,evalTerms (face (Key.mode ⟨i,t,hasPole V (z 4),hasPole V (z 6),o⟩) j) (picture V z)=0 := by
  have a : ground V A=bit (decide (i≠0)) := by
    by_cases h : i=0
    · subst i
      rw [show A=1 from p.md.one,ground_one]
      rfl
    have h' := p.md.prior 0 (by omega)
    rw [ground_small V (show V A<1 from h')]
    simp [bit,h]
  have l : V L≤1 ∧ ground V L=bit t.isSome := by
    cases t with
    | none =>
      rw [show L=1 from p.tp,map_one,ground_one]
      exact ⟨le_rfl,rfl⟩
    | some k => exact ⟨p.tp.1.le,ground_small V p.tp.1⟩
  exact principal V A L z _ _ (p.midBound 0) l.1 a l.2 p.bound p.eq

def signature (V : Valuation K Γ) (z : Fin 11→K) (i : Fin 3)
    (t : Option (Fin 3)) (o : Fin 4) : Key :=
  ⟨i,t,hasPole V (z 4),hasPole V (z 6),o⟩

theorem Chart.marked (p : Chart V A L z i t o) :
    Marked (signature V z i t o) (picture V z) := by
  refine ⟨?_,p.initial⟩
  intro j
  fin_cases j
  · exact p.top_mark 0
  · exact p.top_mark 1
  · exact p.md.mark 1
  · exact p.top_mark 2
  · change (if hasPole V (z 4) then Pin.one else Pin.free).admits (picture V z 4)
    rw [picture_u]
    cases hasPole V (z 4)
    · trivial
    rfl
  · exact p.md.mark 2
  · change (if hasPole V (z 6) then Pin.one else Pin.free).admits (picture V z 6)
    rw [picture_c]
    cases hasPole V (z 6)
    · trivial
    rfl
  · exact p.od.mark 0
  · exact p.od.mark 1
  · exact p.od.mark 2
  exact p.od.mark 3

#print axioms Pin.admits
#print axioms hit
#print axioms fixed
#print axioms Key.mode
#print axioms pins
#print axioms Axis.mark
#print axioms Chart.top_mark
#print axioms Chart.initial
#print axioms signature
#print axioms Chart.marked

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
