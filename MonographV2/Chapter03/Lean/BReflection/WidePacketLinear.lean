module
public import BReflection.WidePacketArithmetic

/-! Soundness of exact scalar combinations of packed coefficient vectors. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 1000000

structure Scheme where
  p : ℕ
  n : ℕ
  fuel : ℕ
  orig : List ℕ
  dim : ℕ
  data : ℕ
  coeffMask : ℕ
  quotientMask : ℕ

def Scheme.key (s : Scheme) (i : ℕ) : ℕ :=
  (s.data >>> (64*i)) % 18446744073709551616

def Scheme.basis (s : Scheme) {A : Type} [CommRing A] (x : ℕ → A) (i : ℕ) : A :=
  evalMKey x s.n 0 (s.key i)

def Valid (s : Scheme) : Prop :=
  s.p ≤ U ∧ Bound s.coeffMask U ∧ Bound s.quotientMask V

theorem validate (s : Scheme) (hp : s.p ≤ U)
    (hm : s.coeffMask + U * B^s.dim = B*s.coeffMask + U)
    (hq : s.quotientMask + V * B^s.dim = B*s.quotientMask + V) : Valid s :=
  ⟨hp, bound_repeated U (by decide) _ _ hm, bound_repeated V (by decide) _ _ hq⟩

def Vanishes (s : Scheme) (z : ℕ) : Prop :=
  ∀ {A : Type} [CommRing A], (s.p : A) = 0 → ∀ x : ℕ → A,
    (∀ raw ∈ s.orig, evalSPoly s.n x (unpackSPoly s.fuel raw) = 0) →
      dot (s.basis x) z s.dim = 0

def Good (s : Scheme) (z : ℕ) : Prop := Bound z U ∧ Vanishes s z
def Partial (s : Scheme) (z k : ℕ) : Prop := k < B → Bound z k ∧ Vanishes s z

theorem partial_zero (s : Scheme) : Partial s 0 0 := by
  intro _
  refine ⟨bound_zero _, ?_⟩
  intro A _ _ x _
  exact dot_zero _ _

theorem add {s : Scheme} {v z k : ℕ} (c : ℕ) (hv : Good s v) (hz : Partial s z k) :
    Partial s (c*v+z) (c*U+k) := by
  intro hb
  obtain ⟨h₁,h₂⟩ := hz (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hb)
  refine ⟨bound_muladd c hv.1 h₁ hb, ?_⟩
  intro A _ hp x h
  rw [dot_muladd _ _ _ hv.1 h₁ hb, hv.2 hp x h, h₂ hp x h, mul_zero, zero_add]

def eqCheck (s : Scheme) (v z k : ℕ) : Bool :=
  let q := (z-v)/s.p
  Nat.blt k B && Nat.beq (v &&& s.coeffMask) v &&
    Nat.beq (q &&& s.quotientMask) q && Nat.beq (s.p*q+v) z

theorem reduce {s : Scheme} (hs : Valid s) (v : ℕ)
    {z k : ℕ} (hz : Partial s z k) (hc : eqCheck s v z k = true) : Good s v := by
  simp only [eqCheck, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
  obtain ⟨⟨⟨hk,hv⟩,hq⟩,he⟩ := hc
  have hv' := bound_mask hs.2.1 hv
  have hq' := bound_mask hs.2.2 hq
  have lim : s.p * V + U < B :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right V hs.1) (Nat.le_refl U))
      (by decide : U*V+U < B)
  refine ⟨hv', ?_⟩
  intro A _ hp x h
  have e := (hz hk).2 hp x h
  rw [← he, dot_muladd _ _ _ hq' hv' lim, hp, zero_mul, zero_add] at e
  exact e

/-- Weighted addition of one coefficient to an already packed vector. -/
theorem cons {A : Type} [CommRing A] (f : ℕ → A) {d i c z w : ℕ}
    (hi : i < d) (hz : Bound z w) (h : c+w < B) :
    Bound (c * B^i + z) (c+w) ∧
    dot f (c * B^i + z) d = (c : A) * f i + dot f z d := by
  have hc : c < B := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have hc' := bound_term i c hc
  have hh : 1*c+w < B := by simpa only [one_mul] using h
  have h₁ := bound_muladd 1 hc' hz hh
  have h₂ := dot_muladd f d 1 hc' hz hh
  simpa only [one_mul, Nat.cast_one, dot_term f d i c hi hc] using And.intro h₁ h₂

def pack (s : Scheme) (idx : ℕ) : List (ℕ × ℕ) → Option (ℕ × ℕ)
  | [] => some (0,0)
  | (m,c)::ps =>
    let i := idx % 16777216
    if Nat.blt i s.dim && Nat.beq (s.key i) m then
      match pack s (idx/16777216) ps with
      | some (z,w) => some (c * B^i + z, c+w)
      | none => none
    else none

theorem pack_sound {A : Type} [CommRing A] (s : Scheme) (x : ℕ → A)
    (ps : List (ℕ × ℕ)) (idx z w : ℕ)
    (h : pack s idx ps = some (z,w)) (hw : w < B) :
    Bound z w ∧ dot (s.basis x) z s.dim = evalSPoly s.n x ps := by
  induction ps generalizing idx z w with
  | nil =>
    simp only [pack, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨bound_zero _, dot_zero _ _⟩
  | cons a ps ih =>
    obtain ⟨m,c⟩ := a
    simp only [pack] at h
    split at h
    · rename_i hi
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hi
      split at h
      · rename_i y v hy
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hy₁,hy₂⟩ := ih _ _ _ hy (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hw)
        obtain ⟨h₁,h₂⟩ := cons (s.basis x) hi.1 hy₁ hw
        refine ⟨h₁, ?_⟩
        rw [h₂,hy₂]
        simp only [Scheme.basis, hi.2, evalSPoly]
      · contradiction
    · contradiction

theorem original {s : Scheme} (v raw idx w : ℕ) (hr : raw ∈ s.orig)
    (h : pack s idx (unpackSPoly s.fuel raw) = some (v,w))
    (hw : w < B) (hs : Valid s) (hm : v &&& s.coeffMask = v) : Good s v := by
  refine ⟨bound_mask hs.2.1 hm, ?_⟩
  intro A _ _ x h₀
  exact (pack_sound s x _ _ _ _ h hw).2.trans (h₀ raw hr)

theorem recover {s : Scheme} {v : ℕ} (raw idx w : ℕ)
    (h : pack s idx (unpackSPoly s.fuel raw) = some (v,w))
    (hw : w < B) (hv : Good s v) : NodeZeroSound s.p s.n s.fuel s.orig raw := by
  intro A _ hp x ho Q hQ
  obtain rfl := List.mem_singleton.mp hQ
  exact (pack_sound s x _ _ _ _ h hw).2.symm.trans (hv.2 hp x ho)

#print axioms validate
#print axioms add
#print axioms reduce
#print axioms pack_sound
#print axioms original
#print axioms recover
end MultiplicationBudget.BReflection.TransferWide.Packet
