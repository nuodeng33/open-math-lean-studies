import TraversalArithmetic.Weight
import TraversalArithmetic.Reduction

namespace TraversalArithmetic

open Finset

variable {I : Type*} [Fintype I]

abbrev OddMask (z : I → ℤ) := {i : I // z i % 2 ≠ 0}

theorem bit_coefficient {x : ℤ} (hx : x%2 ≠ 0) : (x : Bit) = 1 := by
  have hn : (x : Bit) ≠ 0 := fun h => hx ((bit_lift x).mp h)
  exact (show ∀ y : Bit, y ≠ 0 → y=1 by decide) _ hn

theorem mask_read (z c : I → ℤ) :
    (↑(reading z c) : Bit) = ∑ i : OddMask z, (↑(c i.val) : Bit) := by
  let P := fun i => z i % 2 ≠ 0
  unfold reading
  rw [Int.cast_sum, ← Fintype.sum_subtype_add_sum_subtype P]
  have hz : (∑ i : {a // ¬P a}, (↑(z i.val*c i.val) : Bit)) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [Int.cast_mul,(bit_lift (z i.val)).mpr (not_not.mp i.property),zero_mul]
  rw [hz,add_zero]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul, bit_coefficient i.property,one_mul]

theorem odd_mask_even {z c : I → ℤ} (hc : ∀ i, c i%2=1) (h : reading z c % 2 = 0) :
    Fintype.card (OddMask z) % 2 = 0 := by
  have hz := (bit_lift _).mpr h
  rw [mask_read] at hz
  have he : (∑ i : OddMask z, (↑(c i.val) : Bit)) = ∑ _i : OddMask z, (1:Bit) := by
    exact sum_congr rfl (fun i _ => bit_coefficient (by have h' := hc i.val; omega))
  rw [he,sum_const,nsmul_eq_mul,mul_one,card_univ] at hz
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)

theorem odd_mask_cost (z : I → ℤ) : ↑(Fintype.card (OddMask z)) ≤ normSum z := by
  unfold OddMask normSum
  rw [Fintype.card_subtype]
  let S := univ.filter (fun i => z i % 2 ≠ 0)
  have h : ∑ _i ∈ S, (1:ℤ) ≤ ∑ i ∈ S, |z i| := by
    apply sum_le_sum
    intro i hi
    have hv : z i % 2 ≠ 0 := (mem_filter.mp hi).2
    rw [abs_eq_max_neg]; omega
  rw [sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (sum_le_univ_sum_of_nonneg (fun i => abs_nonneg (z i)))

def oddSignal (n : ℕ) (a : I → ℕ) (t : ℕ) (i : I) : ℤ :=
  2 * ↑(a i * t % n) - n

omit [Fintype I] in
theorem odd_signal_odd {n : ℕ} (hn : n%2=1) (a : I → ℕ) (t : ℕ) (i : I) :
    oddSignal n a t i % 2 = 1 := by
  unfold oddSignal
  omega

omit [Fintype I] in
theorem odd_signal_size {p k : ℕ} (hp : 1 < p) (hk : 0 < k)
    (a : I → ℕ) (ha : ∀ i, (a i).Coprime p) {t : ℕ} (ht : t%p ≠ 0) (i : I) :
    |oddSignal (p^k) a t i| < ↑(p^k : ℕ) := by
  have hv : a i * t % (p^k) ≠ 0 := by
    intro e
    have hm : p ∣ p^k := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [pow_succ]
      exact dvd_mul_left _ _
    exact ht (Nat.mod_eq_zero_of_dvd ((ha i).symm.dvd_of_dvd_mul_left
      (dvd_trans hm (Nat.dvd_of_mod_eq_zero e))))
  have hs := Nat.mod_lt (a i * t) (pow_pos (by omega : 0<p) k)
  have h0 : (0:ℤ) < ↑(a i*t%p^k) := by exact_mod_cast Nat.pos_of_ne_zero hv
  rw [oddSignal,abs_lt]
  constructor <;> omega

theorem odd_signal_read (n : ℕ) (a : I → ℕ) (z : I → ℤ) (t : ℕ) :
    reading z (oddSignal n a t) =
      2 * reading z (fun i => ↑(a i * t % n)) - ↑n * ∑ i, z i := by
  unfold reading
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro _ _
  unfold oddSignal
  ring

abbrev Input (p : ℕ) := {t : ℕ // t%p ≠ 0}

theorem odd_signal_constant {p n : ℕ} (hp : 1 < p) (a : I → ℕ) {z : I → ℤ}
    (v : Input p → ℤ) (hv : ∀ t, v t%2=0)
    (h : ∀ t : Input p, reading z (oddSignal n a t.val) = 2 * ↑n * v t) :
    ∃ e : Bit, ∀ t, t%p ≠ 0 → ∑ i : OddMask z, digitNat n (a i.val) t = e := by
  let b : Input p := ⟨1,by rw [Nat.mod_eq_of_lt hp]; decide⟩
  refine ⟨↑(reading z (fun i => ↑(a i * b.val % n))), ?_⟩
  intro t ht
  let w : Input p := ⟨t,ht⟩
  have h₁ := h b
  have h₂ := h w
  rw [odd_signal_read] at h₁ h₂
  have h₃ : reading z (fun i => ↑(a i*w.val%n)) - reading z (fun i => ↑(a i*b.val%n)) =
      ↑n * (v w - v b) := by linarith
  have hz : (↑(v w - v b) : Bit) = 0 := (bit_lift _).mpr (by
    have h₄:=hv w; have h₅:=hv b; omega)
  have he := congrArg (Int.cast (R:=Bit)) h₃
  rw [Int.cast_sub,Int.cast_mul,hz,mul_zero,sub_eq_zero,mask_read z (fun i => ↑(a i*w.val%n))] at he
  simpa only [digitNat,Int.cast_natCast,w] using he


theorem unsigned_odd {p k : ℕ} (hp : 1 < p) (ho : p%2=1) (hk : 0 < k)
    (a : I → ℕ) (ha : ∀ i, (a i).Coprime p)
    (hs : Apart (fun i => (a i : ZMod (p^k))))
    {x y : I → ℤ} {f g : Input p → ℤ} (hx : normSum x ≤ 4) (hy : normSum y ≤ 4)
    (hf : ∀ t : Input p, reading x (oddSignal (p^k) a t.val) = 2 * ↑(p^k : ℕ) * f t)
    (hg : ∀ t : Input p, reading y (oddSignal (p^k) a t.val) = 2 * ↑(p^k : ℕ) * g t)
    (he : ∀ t, |f t|=|g t|) : p^k ≤ 864 ∨ f=g ∨ f= -g := by
  let t₁ : Input p := ⟨1,by rw [Nat.mod_eq_of_lt hp]; decide⟩
  let c := fun t : Input p => oddSignal (p^k) a t.val
  have hn := pow_odd ho k
  have hm : 1 < p^k := Nat.one_lt_pow hk.ne' hp
  have hm' : (0:ℤ) < ↑(p^k : ℕ) := by omega
  have hc (t : Input p) (i : I) : |c t i| < ↑(p^k : ℕ) :=
    odd_signal_size hp hk a ha t.property i
  have hw (t : Input p) (i : I) : c t i % 2 = 1 := odd_signal_odd hn a t.val i
  have hr (t : Input p) : reading (x+y) (c t) = 2 * ↑(p^k : ℕ) * (f t + g t) := by
    rw [read_add,hf,hg]
    ring
  have hv (t : Input p) : (f t + g t)%2=0 := by rcases abs_eq_abs.mp (he t) with h|h <;> omega
  by_cases heq : ∀ i, (x i + y i)%2 = 0
  · right
    by_cases odd : ∃ i, x i%2 ≠ 0
    · exact recover_common hm' hc hw hx hy hf hg he heq odd
    · push Not at odd
      left
      funext t
      have hz := odd_weighted_zero hm' (show (↑(p^k : ℕ) : ℤ)%2=1 by omega)
        (hc t) (hw t) odd hx (hf t)
      have eq := he t
      have hg0 : g t = 0 := by simpa [hz] using eq.symm
      exact hz.trans hg0.symm
  · left
    push Not at heq
    let z := x+y
    have hcst := odd_signal_constant hp a (fun t : Input p => f t+g t) hv hr
    obtain ⟨b,hb⟩ := hcst
    have h₁ : Fintype.card (OddMask z)%2 = 0 := by
      apply odd_mask_even (hw t₁)
      rw [hr]
      rw [mul_assoc]
      omega
    have h₂ : 1 < Fintype.card (OddMask z) := by
      obtain ⟨i,hi⟩ := heq
      have hn₀ : 0 < Fintype.card (OddMask z) :=
        Fintype.card_pos_iff.mpr ⟨⟨i,hi⟩⟩
      omega
    have h₃ : Fintype.card (OddMask z) ≤ 8 := by
      have hcost := (odd_mask_cost z).trans (add_norm x y)
      omega
    have h₄ : Apart (fun i : OddMask z => (a i.val : ZMod (p^k))) :=
      fun i j h => Subtype.ext (hs i.val j.val h)
    exact (odd_power_end ho k hm (fun i : OddMask z => a i.val)
      (fun i => ha i.val) h₄ h₁ h₂ b hb).2 h₃

end TraversalArithmetic
