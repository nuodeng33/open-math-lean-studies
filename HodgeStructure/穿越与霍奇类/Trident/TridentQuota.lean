import TridentProbe
namespace Cross

variable {I : Type*}

def pairs (s d : ℤ) (w : Series I) (D H : I → ℚ) (f : I → ℚ) : Prop :=
  ∃ a b c e : ℤ, ∀ i, f i = (a : ℚ)*D i+(b : ℚ)*leftT s d w i+
      (c : ℚ)*rightT s d w i+(e : ℚ)*H i

theorem if_multiple (s d k : ℤ) (w : Series I) (D H : I → ℚ) (h : s ∣ k) :
    pairs s d w D H (fun i => (k : ℚ)*values s d w i) := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨0,t,-t,0,?_⟩
  intro i
  have e : (s : ℚ)*values s d w i = leftT s d w i - rightT s d w i :=
    congrFun (all_scaled s d w) i
  dsimp only
  rw [Int.cast_mul, mul_comm (s : ℚ), mul_assoc, e, Int.cast_neg,Int.cast_zero]
  ring

theorem quota (s d k : ℤ) :
    pairs s d readings testD (testH d)
      (fun i => (k : ℚ)*values s d readings i) ↔ s ∣ k := by
  constructor
  · rintro ⟨a,b,c,e,h⟩
    have q := h Probe.lr
    simp [testD, testH,leftT,rightT,readings,testL,testR,testZ,
          values,xi,divH,phi,mix,iso_input] at q
    exact ⟨b,by apply (Int.cast_injective (α:=ℚ)); simpa [mul_comm] using q⟩
  · exact if_multiple s d k _ _ _

end Cross
