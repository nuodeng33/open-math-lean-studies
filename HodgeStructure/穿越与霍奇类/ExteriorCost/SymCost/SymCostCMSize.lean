import SymCostSize

namespace SymCost

/-- One signed orbit with one occurrence per coordinate, and unused
    dimension t.  The first distinguished sign is oriented upwards.
    Positive and negative subset sizes are j+1 and h+1.  Switching the
    distinguished coordinate gives a second independent probe. -/
structure Probe (j h D : ℕ) where
  t : ℕ
  u : ℤ
  v : ℤ
  a : ℚ
  b : ℚ
  z : ℚ
  size : j+h+2+t ≤ D
  top : -1 ≤ u ∧ u ≤ 1
  bottom : -1 ≤ v ∧ v ≤ 1
  sign : a = 1 ∨ a = -1
  rest : -(t:ℚ) ≤ z ∧ z ≤ t
  first : (1-b)*((u:ℚ)-v) = 2
  second : (((j:ℚ)+h+1)*(a-b)-1+a)*((u:ℚ)-v) = -2
  level : (1-b)*v + b*(((j:ℚ)+1)*u+((h:ℚ)+1)*v) + z = -1

variable {j h D : ℕ}

theorem two_probes (p : Probe j h D) :
    p.a = -1 ∧ p.u = p.v+1 ∧ p.b = -1 := by
  have hp : 0 < (j:ℚ)+h+2 := by linarith [Nat.cast_nonneg (α:=ℚ) j,Nat.cast_nonneg (α:=ℚ) h]
  have he : (1-p.a)*((p.u:ℚ)-p.v)=2 := by
    apply mul_left_cancel₀ (ne_of_gt hp)
    linarith only [congrArg (fun x : ℚ => ((j:ℚ)+h+1)*x) p.first,p.second]
  have ha : p.a = -1 := p.sign.resolve_left (by intro e; rw [e] at he; norm_num at he)
  rw [ha] at he
  have hv : (p.u:ℚ)=(p.v:ℚ)+1 := by linarith only [he]
  refine ⟨ha,by exact_mod_cast hv,?_⟩
  have f := p.first
  rw [hv] at f
  linarith only [f]

theorem compensation (p : Probe j h D) :
    p.z = ((j:ℚ)+h)*p.v+j ∧ (p.v = 0 ∨ p.v = -1) := by
  obtain ⟨_,hu,hb⟩ := two_probes p
  have he := p.level
  rw [hu,hb,Int.cast_add,Int.cast_one] at he
  exact ⟨by linarith only [he],by have := p.top; have := p.bottom; omega⟩

theorem probe_lower (p : Probe j h D) (hh : j ≤ h) : j+h+2+j ≤ D := by
  obtain ⟨he,hor⟩ := compensation p
  have ht : (j:ℚ) ≤ p.t := by
    rcases hor with e|e
    · rw [e,Int.cast_zero] at he
      linarith only [he,p.rest.2]
    · rw [e,Int.cast_neg,Int.cast_one] at he
      linarith only [he,p.rest.1,show (j:ℚ) ≤ h by exact_mod_cast hh]
  exact (Nat.add_le_add_left (by exact_mod_cast ht) _).trans p.size

def probe_witness (hD : j+h+2+j ≤ D) : Probe j h D where
  t := j
  u := 1
  v := 0
  a := -1
  b := -1
  z := j
  size := hD
  top := by norm_num
  bottom := by norm_num
  sign := Or.inr rfl
  rest := ⟨neg_le_self (Nat.cast_nonneg _),le_rfl⟩
  first := by norm_num
  second := by simp;ring
  level := by simp

theorem probe_exact (hh : j ≤ h) :
    Nonempty (Probe j h D) ↔ j+h+2+j ≤ D :=
  ⟨fun q => q.elim (fun p => probe_lower p hh),fun hD => ⟨probe_witness hD⟩⟩

end SymCost
