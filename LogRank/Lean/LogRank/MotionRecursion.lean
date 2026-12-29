module

public import LogRank.MotionCharge

/-! Rank and density accounting over many orbits with a common subgroup at each density step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {H K : AddSubgroup G}
variable {A R : Finset X} {T T' : Finset Q} {f : X → Q × G → Bool}
  {W U S : Finset (Q × G)}

theorem recurse [Nonempty I] [Fintype Q] (hp : 0 < L) (N : ℕ) (hN : N ≤ steps L c)
    (hG : Spread.Binary G) (hχ : Signs χ) (ha : A.Nonempty) (ht : T.Nonempty)
    (hw : Bundle W T b) (hf : Vertical f c)
    (hr : size f A W < 2^L) (hk : size f A W * 15^k < 16^k)
    (hd : b+k*(tests L c+2) ≤ N) :
    Hit f A T (N * expense (cap L c) + terminal (cap L c)) := by
  induction N generalizing G A T b k with
  | zero =>
    have he := (credit (positive_size f ha (hw.live ht)) hk (tests L c+1) b).2
    exact (he.not_ge hd).elim
  | succ N ih =>
    have hb : b ≤ steps L c := by omega
    have hN' := (Nat.le_succ N).trans hN
    rw [Nat.succ_mul,add_comm (N*expense _),add_assoc]
    rcases alternate hG hχ hw ht ha hf hr hp hb with hu|⟨R,hR,S,hS,hx,hy,hs⟩|⟨H,V,hV,hi,hq,hg⟩
    · exact hu.mono (by omega)
    · obtain ⟨V,hv,hv',hv''⟩ := hw.keep_part hS hy
      have hsmall := smaller f hR (show part S V ⊆ W from fun _ hh =>
        hS (mem_filter.mp hh).1)
      cases k with
      | zero =>
        have he := (credit (positive_size f ha (hw.live ht)) hk (tests L c+1) b).1
        omega
      | succ k =>
        rw [Nat.succ_mul] at hd
        have hrec := ih hN' hG hχ (nonempty_of_mass ha hx) (nonempty_of_mass ht hv') hv''
          hf (hsmall.trans_lt hr) (progress hk (le_trans (Nat.mul_le_mul_left 16 (smaller f (Subset.refl R) (filter_subset _ S))) hs))
          (by omega)
        have hcost := (cap_room hb).1
        have he : A.card ≤ 2^(b+tests L c+1)*R.card :=
          hx.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
        exact (hrec.enlarge hR hv he hv').mono (by unfold expense;omega)
    have hv := nonempty_of_mass ht hq
    obtain ⟨hb',a,hw'⟩ := enter hG hw hv hV hi hg
    have hsmall := child_size f H a W V A
    have hrec := ih hN' (binary_in hG H) (hχ.restrict H) ha hv hw' (hf.along H a)
      (hsmall.trans_lt hr) (keep_iterations hsmall hk) (by omega)
    exact (hrec.up hV hq hi).mono (by unfold expense;omega)

end LogRank.Motion
