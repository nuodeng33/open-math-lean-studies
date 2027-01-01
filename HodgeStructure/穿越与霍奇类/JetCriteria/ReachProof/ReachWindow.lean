import ReachNorm
namespace ReachWindow
open ReachNorm

theorem close (m : ℕ) :
    ∃ a b δ : ℕ, m = a^2+3*b^2+δ ∧ δ^4 ≤ 4608*(m+1) := by
  let a := m.sqrt
  let v := m-a^2
  let b := (v/3).sqrt
  have ha : a^2 ≤ m := by simpa only [sq] using Nat.sqrt_le m
  have hb : b^2 ≤ v/3 := by simpa only [sq] using Nat.sqrt_le (v/3)
  have he : v+a^2=m := by unfold v;omega
  have ht : m < (a+1)^2 := Nat.lt_succ_sqrt' m
  have hv : v ≤ 2*a := by nlinarith
  have hs : v/3 < (b+1)^2 := Nat.lt_succ_sqrt' _
  have hz : v ≤ 3*b^2 + 6*b + 2 := by
    have h : (b+1)^2=b^2+2*b+1 := by ring
    omega
  let δ := v-3*b^2
  have hδ : δ ≤ 6*b+2 := by unfold δ;omega
  refine ⟨a,b,δ,by unfold δ;omega,?_⟩
  have hu : δ^2 ≤ (6*b+2)^2 := Nat.pow_le_pow_left hδ _
  have lb : b ≤ b^2 := by
    cases b <;> nlinarith
  have qb : 3*b^2 ≤ 2*a := by omega
  have hv' : δ^2 ≤ 48*a+8 := by nlinarith only [lb,qb,hu]
  have ht' := Nat.pow_le_pow_left hv' 2
  have la : a ≤ a^2 := by cases a <;> nlinarith
  nlinarith only [la,ha,ht']

theorem correction (m : ℕ) :
    ∃ a b δ : ℕ, m = a^2+3*b^2+δ ∧ δ^4 ≤ 4608*(m+1) ∧
      ∃ k l s : ℤ, k.natAbs^2 ≤ δ ∧ l.natAbs ≤ k.natAbs ∧ s.natAbs < 3*k.natAbs+2 ∧
        form (2*k+1) k l s=δ := by
  obtain ⟨a,b,δ,h,hδ⟩ := close m
  obtain ⟨l,s,hl,hs,eq⟩ := adjust (δ:ℤ)
  simp at hl hs eq
  exact ⟨a,b,δ,h,hδ,δ.sqrt,l,s,by simpa [sq] using Nat.sqrt_le δ,by simpa,by simpa,eq⟩

end ReachWindow
