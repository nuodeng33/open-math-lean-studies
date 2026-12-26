module
public import BReflection.WordPermutation
public import BReflection.WidePacketPacked

/-!
A monomial shift can be reused across all polynomials with appropriate
support. The checked permutation acts on a table of monomial keys and
on its coefficient vectors in exactly the same way.
-/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 2400000
set_option maxRecDepth 40000

def Layer.test (d mark : ℕ) (g : Layer) : Bool :=
  Nat.beq (g.low &&& mark) g.low && Nat.beq (g.low &&& g.high) 0 &&
    Nat.blt g.high (B^d)

def action : List Layer → ℕ → ℕ
  | [], x => x
  | g::gs, x => action gs (g.act x)

theorem action_perm {d mark : ℕ} (hm : Bound mark 1)
    (gs : List Layer) (test : gs.all (Layer.test d mark) = true) :
    ∃ σ : Equiv.Perm (Fin d), ∀ (x : ℕ) (i : Fin d),
      digit (action gs x) i = digit x (σ i) := by
  induction gs with
  | nil => exact ⟨Equiv.refl _,fun _ _ => rfl⟩
  | cons g gs ih =>
    rw [List.all_cons,Bool.and_eq_true] at test
    obtain ⟨hg,ht⟩ := test
    simp only [Layer.test,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at hg
    have safe : g.Safe d := ⟨bound_mask hm hg.1.1,hg.1.2,hg.2⟩
    obtain ⟨σ,hσ⟩ := ih ht
    refine ⟨σ.trans (Layer.perm safe),?_⟩
    intro x i
    rw [action,hσ,Layer.apply_digit safe]
    rfl

theorem key_digit (s : Scheme) (i : ℕ) : s.key i = digit s.data i := by
  simp only [Scheme.key,Nat.shiftRight_eq_div_pow,digit,show B = 2^64 by decide,←pow_mul]

def checkData (n x : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => mkeyExpsLe n 16 (x%B) && checkData n (x/B) d

theorem data_ok (n x d : ℕ) (h : checkData n x d = true) :
    ∀ i < d, mkeyExpsLe n 16 (digit x i) = true := by
  induction d generalizing x with
  | zero => intro i hi; omega
  | succ d ih =>
    rw [checkData,Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => rw [digit_zero]; exact h.1
    | succ i => rw [digit_succ]; exact ih _ h.2 i (by omega)

abbrev keyMax : ℕ := 72057594037927935

structure Ready (s : Scheme) (mark : ℕ) : Prop where
  one : Bound mark 1
  cap : Bound s.data keyMax
  cells : ∀ i < s.dim, mkeyExpsLe s.n 16 (s.key i) = true

theorem prepare (s : Scheme) (mark : ℕ)
    (h : mark + B^s.dim = B*mark+1)
    (hcap : s.data &&& (keyMax*mark) = s.data)
    (hcheck : checkData s.n s.data s.dim = true) : Ready s mark := by
  have hu := bound_repeated 1 (by decide) s.dim mark (by simpa only [one_mul] using h)
  have hb : Bound (keyMax * mark) keyMax := by
    simpa only [Nat.add_zero, Nat.mul_one] using
      bound_muladd keyMax hu (bound_zero 0) (by decide)
  refine ⟨hu,bound_mask hb hcap,?_⟩
  intro i hi
  rw [key_digit]
  exact data_ok _ _ _ hcheck _ hi

def Routes (s : Scheme) (k mask : ℕ) (gs : List Layer) : Prop :=
  ∃ σ : Equiv.Perm (Fin s.dim), (∀ (x : ℕ) (i : Fin s.dim),
    digit (action gs x) i = digit x (σ i)) ∧
    Bound mask 1 ∧ mkeyExpsLe s.n 15 k = true ∧
    ∀ i : Fin s.dim, digit mask i = 1 → s.key (σ i) = s.key i + k

def routeCheck (s : Scheme) (mark k mask : ℕ) (gs : List Layer) : Bool :=
  gs.all (Layer.test s.dim mark) && Nat.beq (mask &&& mark) mask &&
  mkeyExpsLe s.n 15 k && Nat.ble k keyMax &&
  Nat.beq ((action gs s.data) &&& ((B-1)*mask))
    ((k*mask+s.data) &&& ((B-1)*mask))

theorem route {s : Scheme} {mark : ℕ} (r : Ready s mark) (k mask : ℕ) (gs : List Layer)
    (h : routeCheck s mark k mask gs = true) : Routes s k mask gs := by
  simp only [routeCheck,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hg,hm⟩,hk⟩,hw⟩,he⟩ := h
  obtain ⟨σ,hσ⟩ := action_perm r.one gs hg
  have hmask := bound_mask r.one hm
  refine ⟨σ,hσ,hmask,hk,?_⟩
  intro i hi
  have hd := congrArg (fun x => digit x i) he
  change digit _ i = digit _ i at hd
  have hlt : k*1 + keyMax < B := by unfold keyMax B at *; omega
  rw [digit_mask hmask,digit_mask hmask,ite_eq_left hi,ite_eq_left hi,hσ,
    digit_lin k hmask r.cap hlt,hi,Nat.mul_one] at hd
  rw [key_digit,key_digit,hd,Nat.add_comm]

theorem dot_sum {A : Type} [CommRing A] (f : ℕ → A) (x d : ℕ) :
    dot f x d = ∑ i : Fin d, (digit x i : A) * f i := by
  induction d generalizing x f with
  | zero => simp [dot]
  | succ d ih =>
    rw [dot,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,digit_zero,Fin.val_succ,digit_succ]

theorem transport {s : Scheme} {mark : ℕ} (r : Ready s mark)
    {k mask : ℕ} {gs : List Layer} (h : Routes s k mask gs)
    (a b : ℕ) (ha : a &&& ((B-1)*mask) = a) (hb : action gs b = a)
    {A : Type} [CommRing A] (x : ℕ → A) :
    dot (s.basis x) b s.dim = dot (s.basis x) a s.dim * evalMKey x s.n 0 k := by
  obtain ⟨σ,hσ,hm,hk,hkeys⟩ := h
  rw [dot_sum,dot_sum,Finset.sum_mul]
  rw [← Equiv.sum_comp σ (fun j => (digit b j : A) * s.basis x j)]
  refine Finset.sum_congr rfl ?_
  intro i _
  have val := hσ b i
  rw [hb] at val
  rw [←val]
  by_cases hi : digit mask i = 1
  · unfold Scheme.basis
    rw [hkeys i hi,evalMKey_add_of_le x (by decide : 16+15 ≤ 31) _ _ _ _
      (r.cells i i.isLt) hk,mul_assoc]
  · have hz : digit a i = 0 := by
      rw [←ha,digit_mask hm,ite_eq_right hi]
    rw [hz,Nat.cast_zero,zero_mul,zero_mul,zero_mul]

theorem move {s : Scheme} {mark : ℕ} (hs : Valid s) (r : Ready s mark)
    {k mask : ℕ} {gs : List Layer} (h : Routes s k mask gs)
    (b : ℕ) {a : ℕ} (h₀ : Good s a) (ha : a &&& ((B-1)*mask) = a)
    (hb : action gs b = a) (hm : b &&& s.coeffMask = b) : Good s b := by
  refine ⟨bound_mask hs.2.1 hm,?_⟩
  intro A _ hp x ho
  rw [transport r h a b ha hb x,h₀.2 hp x ho,zero_mul]

#print axioms action_perm
#print axioms route
#print axioms transport
#print axioms move
end MultiplicationBudget.BReflection.TransferWide.Packet
