import JetPairBase

namespace EndJet

variable {K G : Type*} [AddCommGroup K] [AddCommGroup G]
variable (A : Op K G) (F : State K G → State K G) (r : ℕ) (x : K) (y : G)

theorem head_zero (j : ℕ) :
    (first A r x y (j+2)).long 0 = 0 := by
  rw [first]
  simp [combine, linear, pureSlot, basic, short_base]

theorem tail (j : ℕ) (h : j ≤ r+1) :
    (first A r x y (j+1)).long j = A.d x + A.b y := by
  induction j with
  | zero => simp [first, combine, linear, base, pureSlot]
  | succ j ih =>
    rw [first]
    simp only [combine, linear, pureSlot, Nat.succ_ne_zero,
      false_or, Nat.not_lt.mpr h, ite_false, Nat.add_sub_cancel,
      ih (by omega), add_zero]

theorem short_end :
    (first A r x y (r+2)).short = A.c x := by
  rw [first]
  simp [combine,linear,pureSlot,basic,short_base]

def Kills : Prop :=
  ∀ (k : K) (g : G), second A F r k g (r+3) = emptySlot

variable {A F r}
theorem first_pair (hf : F emptySlot = emptySlot) (h : Kills A F r) (x : K) (y : G) :
    A.b (A.c x)=0 ∧ A.c (A.d x + A.b y) + A.g (A.c x)=0 := by
  have hm := h x y
  have h₁ := congrArg (fun z => z.long 0) hm
  have h₂ := congrArg State.short hm
  rw [second,vanish,hf] at h₁ h₂
  simp only [combine,addSlot,linear,pureSlot,short_end,head_zero] at h₁ h₂
  rw [tail A r x y (r+1) (by omega)] at h₂
  simp [emptySlot,pureSlot] at h₁ h₂
  exact ⟨h₁, by simpa using h₂⟩

theorem base_empty (r : ℕ) (y : G) (j : ℕ) :
    base r (0:K) y (j+1) = emptySlot := by
  have hs : (base r (0:K) y (j+1)).long = (emptySlot : State K G).long := by
    funext i
    rw [basic]
    simp [emptySlot,pureSlot]
  have hp := short_base r (0:K) y j
  cases hh : base r (0:K) y (j+1) with
  | mk l s =>
    rw [hh] at hs hp
    exact congrArg₂ State.mk hs hp

theorem forward (hf : F emptySlot = emptySlot)
    (y : G) (i : ℕ) (hi : i ≤ r+1) :
    (second A F r 0 y (i+2)).long i = A.d (A.b y) + A.b (A.g y) := by
  induction i with
  | zero =>
    rw [second,base_empty,hf]
    simp [combine,addSlot,linear,first,base,emptySlot,pureSlot]
  | succ j ih =>
    rw [second,base_empty,hf]
    simp only [combine,addSlot,linear,emptySlot,pureSlot,Nat.succ_ne_zero,
      false_or, Nat.not_lt.mpr hi, ite_false, Nat.add_sub_cancel,
      ih (by omega),add_zero]

theorem second_pair (hf : F emptySlot = emptySlot)
    (h : Kills A F r) (y : G) :
    A.d (A.b y) + A.b (A.g y)=0 := by
  have hp := forward (A:=A) hf y (r+1) (r:=r) (Nat.le_refl _)
  rw [h] at hp
  simpa [emptySlot,pureSlot] using hp.symm

end EndJet
