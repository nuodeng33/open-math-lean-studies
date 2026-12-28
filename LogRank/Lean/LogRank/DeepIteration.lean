module

public import LogRank.DeepRound

/-! Iterate with a fixed test horizon, an increasing polynomial degree, and a shrinking coefficient bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}



variable {K v : ℕ} {g : X → Y → Bool} [Fintype X]

theorem deep_many (hk : 1 ≤ k) (hv : 2^(32768*k^2) ≤ v) (hb : b = v^k)
    (hr : (Paths.signed g).rank ≤ b^k) (hkK : k ≤ K)
    (hd : lastLength j K ≤ 2^(3*k)) (h : LongState g z T b v t (j+10) K c) :
    ∃ (V : Type) (_inst : Fintype V) (u : X → V → ℝ) (U : X → Finset Y),
      Counts b (2*k*j) T U ∧
        LongState g u U b v (t+j) 10 (lastLength j K) (longSize k j K c) := by
  induction j generalizing t K c Z T with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨Z,inferInstance,z,T,Counts.self h.2.1 _,h⟩
  | succ j ih =>
    obtain ⟨V,inst,u,U,hC,hU⟩ := deep_round hk hkK hv hb hr (two_k_le hd) (by omega) h
    rw [show j+1+10-1 = j+10 by omega] at hU
    rw [lastLength] at hd
    obtain ⟨V',inst',u',U',hC',hU'⟩ := ih (by omega) hd hU
    rw [show t+1+j = t+(j+1) by omega] at hU'
    rw [Nat.mul_succ,Nat.add_comm (2*k*j)]
    exact ⟨V',inst',u',U',hC.trans hC',hU'⟩

omit [Fintype X] in
theorem Represents.extend {x : X} {y : Y} (hk : k ≤ K)
    (h : Represents g z b m k x y) : Represents g z b m K x y := by
  obtain ⟨f,hf,hen,hval⟩ := h
  refine ⟨Square.prolong f,?_,(prolong_en hk f).trans_le hen,fun i => ?_⟩
  · exact (prolong_of hk f (empty Z k)).trans hf
  rw [prolong_eval hk, hval]

variable [Fintype Y] [Nonempty Y]

theorem deep_start (v : ℕ) (hb : 2 ≤ b) (hr : (bitMatrix g).rank ≤ b^m) :
    ∃ z : X → Fin (Paths.signed g).rank → ℝ,
      LongState g z (fun _ => univ) b v 0 (m+1+10) (m+1) (m+1) := by
  obtain ⟨z,p,hz,hp,he⟩ := Angle.bit_chart g
  refine ⟨fun i => (√(((bitMatrix g).rank:ℝ)+1))⁻¹ • z i,?_,fun _ => univ_nonempty,
    ?_,fun i y _ => (first_rep hb hp he hr i y).extend (by omega)⟩
  · rw [Fintype.card_fin]
    exact (Paths.signed_rank g).trans (initial_size hr hb)
  intro i
  rw [allowance,pow_zero,mul_one]
  apply le_trans _ (one_le_pow₀ (b_one hb))
  rw [Square.en_factor,inv_pow,Real.sq_sqrt (by positivity),
    inv_mul_le_iff₀ (by positivity),mul_one]
  exact hz i

end LogRank.Rounds
