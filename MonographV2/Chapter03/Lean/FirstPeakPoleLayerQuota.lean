import FirstPeakPoleLayerOuter

/-! Interpolate between the three integer weights with genuine field elements. The phase of the middle scale need not be fixed. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
open Weighted
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation K Γ) (ρ δ : K)

def Mode (s t : Side) (v : K) :=
  (s=.meeting ∧ t=.outer ∧ (ν v<1 ∨ v=1 ∧ ν δ≤ν ρ^2)) ∨
  (s=.inner ∧ t=.meeting ∧ (ν v<1 ∨ v=1) ∧ ν δ≤ν ρ^2)

structure Band (s t : Side) (u v : K) : Prop where
  top : ν u<1
  lower : ν v≤1
  physical : u*v=ρ
  size : ν (depth s t u v)=ν δ
  ninth : ν (slope s t u v)=max (ν δ^3) (ν ρ^6)
  choice : Mode ν ρ δ s t v

theorem upper_band (p : ρ≠0) (hi : ν δ<ν ρ) (lo : ν ρ^2<ν δ) :
    Band ν ρ δ .meeting .outer (δ/ρ) (ρ^2/δ) := by
  have rp := ν.pos_iff.mpr p
  have dp : 0<ν δ := zero_le.trans_lt lo
  have d := ν.pos_iff.mp dp
  let u := δ/ρ
  let v := ρ^2/δ
  have hu : ν u<1 := by rw [show u=δ/ρ by rfl,map_div₀,div_lt_one₀ rp];exact hi
  have hv : ν v<1 := by rw [show v=ρ^2/δ by rfl,map_div₀,map_pow,div_lt_one₀ dp];exact lo
  have uv : u*v=ρ := by unfold u v;field_simp
  have eq : u^2*v=δ := by rw [sq,mul_assoc,uv];exact div_mul_cancel₀ _ p
  refine ⟨hu,hv.le,uv,?_,?_,Or.inl ⟨rfl,rfl,Or.inl hv⟩⟩
  · change ν (u^2*v^1)=ν δ
    rw [pow_one,eq]
  have low : ν ρ^6≤ν δ^3 := by
    rw [show (6:ℕ)=2*3 from rfl,pow_mul]
    exact pow_le_pow_left₀ zero_le lo.le _
  change ν (u^6*v^3)=_
  rw [max_eq_left low,show (6:ℕ)=2*3 from rfl,pow_mul,←mul_pow,eq,map_pow]

theorem lower_band [IsAlgClosed K] (p : ρ≠0) (hi : ν δ<ν ρ^2) (lo : ν ρ^4<ν δ) :
    ∃ u v : K, Band ν ρ δ .inner .meeting u v := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (δ/ρ^2) (by decide : 0<2)
  have rp := ν.pos_iff.mpr p
  have e : ν u^2=ν δ/ν ρ^2 := by rw [←map_pow,hu,map_div₀,map_pow]
  have top : ν u<1 := by
    by_contra! k
    exact ((div_lt_one₀ (pow_pos rp _)).mpr hi).not_ge (e ▸ one_le_pow₀ (n:=2) k)
  have low : ν ρ<ν u := by
    by_contra! k
    have h := pow_le_pow_left₀ zero_le k 2
    rw [e,div_le_iff₀ (pow_pos rp _),←pow_add] at h
    exact lo.not_ge h
  have pos := rp.trans low
  let v := ρ/u
  have uv : u*v=ρ := mul_div_cancel₀ _ (ν.pos_iff.mp pos)
  have small : ν v<1 := by rw [show v=ρ/u by rfl,map_div₀,div_lt_one₀ pos];exact low

  refine ⟨u,v,top,small.le,uv,?_,?_,Or.inr ⟨rfl,rfl,Or.inl small,hi.le⟩⟩
  · change ν (u^4*v^2)=ν δ
    rw [show u^4*v^2=u^2*(u*v)^2 by ring,uv,hu,div_mul_cancel₀ _ (pow_ne_zero _ p)]
  have bound : ν δ^3≤ν ρ^6 := by
    rw [show (6:ℕ)=2*3 from rfl,pow_mul]
    exact pow_le_pow_left₀ zero_le hi.le _
  change ν (u^6*v^6)=_
  rw [max_eq_right bound,←mul_pow,uv,map_pow]

theorem pick_band [IsAlgClosed K] (p : ρ≠0) (sm : ν ρ<1) (lo : ν ρ^4≤ν δ) (hi : ν δ<ν ρ) :
    ∃ s t : Side, ∃ u v : K, Band ν ρ δ s t u v := by
  have bound (k : ν δ≤ν ρ^2) : ν δ^3≤ν ρ^6 := by
    rw [show (6:ℕ)=2*3 from rfl,pow_mul]
    exact pow_le_pow_left₀ zero_le k _
  rcases lt_trichotomy (ν δ) (ν ρ^2) with a|a|a
  · rcases lo.eq_or_lt with b|b
    · refine ⟨.inner,.meeting,ρ,1,sm,(map_one ν).le,mul_one _,?_,?_,
        Or.inr ⟨rfl,rfl,Or.inr rfl,a.le⟩⟩
      · change ν (ρ^4*1^2)=ν δ
        rw [one_pow,mul_one,map_pow,b]
      change ν (ρ^6*1^6)=_
      rw [one_pow,mul_one,map_pow,max_eq_right (bound a.le)]
    obtain ⟨u,v,h⟩ := lower_band ν ρ δ p a b
    exact ⟨.inner,.meeting,u,v,h⟩
  · refine ⟨.meeting,.outer,ρ,1,sm,(map_one ν).le,mul_one _,?_,?_,
      Or.inl ⟨rfl,rfl,Or.inr ⟨rfl,a.le⟩⟩⟩
    · change ν (ρ^2*1^1)=ν δ
      rw [one_pow,mul_one,map_pow,a]
    change ν (ρ^6*1^3)=_
    rw [one_pow,mul_one,map_pow,max_eq_right (bound a.le)]
  exact ⟨.meeting,.outer,_,_,upper_band ν ρ δ p hi a⟩

#print axioms upper_band
#print axioms lower_band
#print axioms pick_band
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Mask the fifth entry and the ninth correction already below the fixed sixth power before taking a maximum. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace PolarLayer
open FiniteLayer Weighted
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {ν : Valuation K Γ} {ρ δ : K}

def quota (R D : Γ) (i : Fin 9) :=
  if i=4 then R^4 else if i=1 then max (D^3) (R^6) else D^grades i

theorem quota_eq (ν : Valuation K Γ) (ρ d b : K) {D : Γ}
    (e : ν d=D) (f : ν b=max (D^3) (ν ρ^6)) (i : Fin 9) :
    ν (rates ρ d b i)=quota (ν ρ) D i := by
  fin_cases i <;> simp [rates,quota,grades,map_pow,e,f]

theorem realize {A : ValuationSubring K} {d b : K} (x : Fin 9 → K)
    (hd : A.valuation d=A.valuation δ) (hb : A.valuation b=max (A.valuation δ^3) (A.valuation ρ^6))
    (p : ρ≠0) (q : δ≠0) (h : ∀ i, A.valuation (x i)≤quota (A.valuation ρ) (A.valuation δ) i) :
    ∃ y : Fin 9 → A, ∀ i, x i=rates ρ d b i*A.subtype (y i) := by
  let r := rates ρ d b
  have e (i : Fin 9) : A.valuation (r i)=quota (A.valuation ρ) (A.valuation δ) i :=
    quota_eq _ _ _ _ hd hb i
  have pos (i : Fin 9) : 0<A.valuation (r i) := by
    rw [e,quota]
    split
    · exact pow_pos (A.valuation.pos_iff.mpr p) _
    split
    · exact lt_max_of_lt_left (pow_pos (A.valuation.pos_iff.mpr q) _)
    exact pow_pos (A.valuation.pos_iff.mpr q) _
  have l (i : Fin 9) : A.valuation (x i/r i)≤1 := by
    rw [map_div₀,div_le_one₀ (pos i),e]
    exact h i
  exact ⟨fun i => liftTo A _ (l i),fun i =>
    (mul_div_cancel₀ _ (A.valuation.pos_iff.mp (pos i))).symm⟩

def included (ν : Valuation K Γ) (ρ : K) (x : Fin 9 → K) (i : Fin 9) :=
  i≠4 ∧ (i=1 → ν ρ^6<ν (x i))

open scoped Classical in
def masked (ν : Valuation K Γ) (ρ : K) (x : Fin 9 → K) (i : Fin 9) :=
  if included ν ρ x i then x i else 0

theorem cover {x : Fin 9 → K} (g : ν (x 4)<ν ρ^4)
    (h : ∀ i, ν (masked ν ρ x i)≤ν δ^grades i) (i : Fin 9) :
    ν (x i)≤quota (ν ρ) (ν δ) i := by
  by_cases e : i=4
  · subst i
    exact g.le
  have p := h i
  rw [quota,ite_eq_right e]
  by_cases m : i=1
  · subst i
    rw [ite_eq_left rfl]
    rcases le_or_gt (ν (x 1)) (ν ρ^6) with a|a
    · exact le_max_of_le_right a
    rw [masked,ite_eq_left (show included ν ρ x 1 from ⟨e,fun _ => a⟩)] at p
    exact le_max_of_le_left p
  rw [masked,ite_eq_left (show included ν ρ x i from ⟨e,fun f => (m f).elim⟩)] at p
  rw [ite_eq_right m]
  exact p

#print axioms quota_eq
#print axioms realize
#print axioms cover
end PolarLayer
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
