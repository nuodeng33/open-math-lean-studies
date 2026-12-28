module

public import PencilTwist.Leading

@[expose] public section

namespace MultiplicationBudget.PencilTwist
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 25000
variable (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
variable {E : Type} [Field E] [Algebra T E] [IsFractionRing T E]
local notation "ι" => algebraMap T E
local notation "ρ" => IsLocalRing.residue T

theorem integral_two (π : T) (hp : Irreducible π) (x y : E) :
    ∃ m : ℕ, ∃ a b : T, ι a = x*(ι π)^m ∧ ι b = y*(ι π)^m ∧
      (m = 0 ∨ ρ a ≠ 0 ∨ ρ b ≠ 0) := by
  obtain ⟨m,w,hw,hm⟩ := integral_tuple T π hp (![x,y] : Fin 2 → E)
  refine ⟨m,w 0,w 1,hw 0,hw 1,?_⟩
  rcases hm with h|⟨i,hi⟩
  · exact Or.inl h
  fin_cases i
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

variable [CharZero (IsLocalRing.ResidueField T)]

/-- At C infinity the common pole scale is the maximum of the sum
of the first two group orders and the last group order. -/
theorem comparison_C {C : E} (P : OddPole T C) (h : Anisotropic (IsLocalRing.ResidueField T))
    (a b A B u i v o : T) (hA : NoA (ρ A)) (hb : NoB (ρ a) (ρ b))
    (c p l j x y : E) :
    6*C ≠ potential (ι a) (ι b) (ι A) (ι B) (ι u) (ι i) (ι v) (ι o) c p l j x y := by
  intro he
  obtain ⟨n,c',p',hc,hp,hn⟩ := integral_two T P.π P.prime c p
  obtain ⟨w,l',j',hl,hj,hw⟩ := integral_two T P.π P.prime l j
  obtain ⟨b₀,x',y',hx,hy,hb₀⟩ := integral_two T P.π P.prime x y
  let m := max (n+w) b₀
  let r := P.π^n
  let s := P.π^w
  let k := P.π^(m-(n+w))
  let t := P.π^(m-b₀)
  let g := cleared a b A B u i v o c' p' l' j' (x'*t) (y'*t) r s k
  have hg : m = 0 ∨ ρ g ≠ 0 := by
    by_cases h0 : m = 0
    · exact Or.inl h0
    right
    have hπ : ρ P.π = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr P.prime.not_isUnit
    have hzero (j : ℕ) (hj : j ≠ 0) : ρ (P.π^j) = 0 := by rw [map_pow,hπ,zero_pow hj]
    have hr : (ρ r = 0 ∧ (ρ c' ≠ 0 ∨ ρ p' ≠ 0)) ∨ ρ r = 1 := by
      by_cases hn0 : n = 0
      · exact Or.inr (by rw [show r = 1 by simp [r,hn0],map_one])
      exact Or.inl ⟨hzero n hn0,hn.resolve_left hn0⟩
    have hs : (ρ s = 0 ∧ (ρ l' ≠ 0 ∨ ρ j' ≠ 0)) ∨ ρ s = 1 := by
      by_cases hw0 : w = 0
      · exact Or.inr (by rw [show s = 1 by simp [s,hw0],map_one])
      exact Or.inl ⟨hzero w hw0,hw.resolve_left hw0⟩
    have hk : (ρ k = 0 ∧ (ρ (x'*t) ≠ 0 ∨ ρ (y'*t) ≠ 0)) ∨ ρ k = 1 := by
      by_cases hl₀ : m = n+w
      · exact Or.inr (by simp [k,hl₀])
      have hm : m = b₀ := by unfold m at *;omega
      refine Or.inl ⟨hzero _ (by unfold m at *;omega),?_⟩
      rw [show t = 1 by simp [t,hm],mul_one,mul_one]
      exact hb₀.resolve_left (by omega)
    have ha : ρ r = 0 ∨ ρ s = 0 ∨ ρ k = 0 := by
      by_cases hn0 : n = 0
      · by_cases hw0 : w = 0
        · exact Or.inr (Or.inr (hzero _ (by omega)))
        exact Or.inr (Or.inl (hzero _ hw0))
      exact Or.inl (hzero _ hn0)
    rw [show g = cleared _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ from rfl,clearing_map]
    exact survives h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hb hr hs hk ha
  refine odd_pole_ne_even P m 6 g (by rw [map_ofNat];norm_num) hg ?_
  have hrs : ι r * ι s * ι k = (ι P.π)^m := by
    simp only [r,s,k,map_pow,← pow_add]
    rw [show n+w+(m-(n+w))=m by unfold m;omega]
  have hx' : ι (x'*t) = x*(ι P.π)^m := by
    rw [map_mul,hx,mul_assoc,show ι t = (ι P.π)^(m-b₀) by unfold t;rw [map_pow],
      ←pow_add,show b₀+(m-b₀)=m by unfold m;omega]
  have hy' : ι (y'*t) = y*(ι P.π)^m := by
    rw [map_mul,hy,mul_assoc,show ι t = (ι P.π)^(m-b₀) by unfold t;rw [map_pow],
      ←pow_add,show b₀+(m-b₀)=m by unfold m;omega]
  have hv := clearing_identity (ι a) (ι b) (ι A) (ι B) (ι u) (ι i) (ι v) (ι o) c p l j x y
    (ι r) (ι s) (ι k)
  rw [hrs,←he,←hx',←hy'] at hv
  change _ = ι (cleared a b A B u i v o c' p' l' j' (x'*t) (y'*t) r s k)
  rw [clearing_map,hc,hp,hl,hj,map_ofNat,mul_comm 2 m,pow_mul]
  have hr : (ι P.π)^n = ι r := (map_pow ι P.π n).symm
  have hs : (ι P.π)^w = ι s := (map_pow ι P.π w).symm
  rw [hr,hs,←hv]
  ring

#print axioms comparison_C
end
end MultiplicationBudget.PencilTwist
