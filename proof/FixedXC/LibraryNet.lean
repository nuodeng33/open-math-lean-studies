module

public import FixedXC.LibraryRay
public import Mathlib.Data.Fintype.Pi

/-! Count the direction nets on all pivot branches, with explicit mesh sizes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary StructureCompetition Set

namespace Library.Rounding

variable {n k t j d : ℕ} {K : Set (Fin n → ℝ)}

def factor (n k d : ℕ) : ℕ := (max n 1)^(k+d) * (d+1)

theorem dictionary_bound (hc : IsCompact K) (hn : K.Nonempty) (hb : ∀ x ∈ K, Conic.Box x)
    (hr : Set.finrank ℝ K ≤ k+(d+1)) (ht : 0 < t) (hj : 1 ≤ j)
    (hm : factor n k d * (t+1)^d ≤ j) : error K (k+1) j ≤ ((d:ℝ)+1) / t := by
  classical
  obtain ⟨D,_,he⟩ := finite_conic_menu (Submodule.span ℝ K) hr
  choose R hR using fun i => approx ht (D i)
  let M := Fin ((max n 1)^(k+(d+1)-1)) × Key d t
  have hm' : Fintype.card M ≤ j := by
    simpa [M,Key,Fintype.card_fun,factor,Nat.mul_assoc,Nat.add_assoc] using hm
  let e := (Fintype.equivFin M).toEmbedding.trans (Fin.castLEEmb hm')
  let _ : Nonempty M := ⟨⟨0,Conic.count_pos n (k+(d+1))⟩,0,fun _ => 0⟩
  let W (l : Fin j) := R (Function.invFun e l).1 (Function.invFun e l).2
  apply error_le_of_covers hc hn hj (D := W)
  intro x hx
  obtain ⟨i,a,ha,hx'⟩ := he x (Submodule.subset_span hx) (hb x hx)
  obtain ⟨p,c,h⟩ := hR i a ha (fun l => hx' ▸ (hb x hx l).2)
  have heq : Function.invFun e (e (i,p)) = (i,p) := Function.leftInverse_invFun e.injective _
  refine ⟨e (i,p),c,?_⟩
  simp only [W,heq,←hx']
  exact h

theorem unit_bound (hc : IsCompact K) (hn : K.Nonempty) (hb : ∀ x ∈ K, Conic.Box x)
    (w : ℕ) (hj : 1 ≤ j) : error K w j ≤ 1 := by
  apply error_le_of_covers hc hn hj (D := fun _ => Conic.zeroDict _ _)
  intro x hx
  obtain ⟨a,_,ha⟩ := Conic.reaches_zero (Conic.zeroDict n w)
  refine ⟨⟨0,hj⟩,a,?_⟩
  rw [ha]
  exact (dist_pi_le_iff zero_le_one).mpr fun i => by
    simpa [Real.dist_eq,abs_of_nonneg (hb x hx i).1] using (hb x hx i).2

private theorem scale (B j d : ℕ) (hB : 0 < B) (hd : 0 < d) :
    ∃ t : ℕ, j < B * (t+2)^d ∧ (0 < t → B * (t+1)^d ≤ j) := by
  have hex : ∃ t : ℕ, j < B * (t+2)^d :=
    ⟨j,(show j < j+2 by omega).trans_le
      ((Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ hB))⟩
  let t := Nat.find hex
  refine ⟨t,Nat.find_spec hex,fun ht => ?_⟩
  have h := le_of_not_gt (Nat.find_min hex (show t-1 < t by omega))
  rwa [show t-1+2 = t+1 by omega] at h

theorem upper (hc : IsCompact K) (hn : K.Nonempty) (hb : ∀ x ∈ K, Conic.Box x)
    (hr : Set.finrank ℝ K ≤ k+(d+1)) (hd : 0 < d) (hj : 1 ≤ j) :
    (j:ℝ) * (error K (k+1) j)^d ≤ factor n k d * (3*((d:ℝ)+1))^d := by
  have hf : 0 < factor n k d :=
    Nat.mul_pos (Nat.pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) (Nat.succ_pos _)
  obtain ⟨t,ht,hprev⟩ := scale _ j _ hf hd
  have hnum : (j : ℝ) ≤ factor n k d * ((t:ℝ)+2)^d := by exact_mod_cast ht.le
  have hn' := nonnegative hc hn (k+1) hj
  have hmul : ((t:ℝ)+2)*error K (k+1) j ≤ 3*((d:ℝ)+1) := by
    rcases Nat.eq_zero_or_pos t with he|hp
    · rw [he,Nat.cast_zero]
      linarith [unit_bound hc hn hb (k+1) hj, Nat.cast_nonneg (α := ℝ) d]
    have hq := dictionary_bound hc hn hb hr hp hj (hprev hp)
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast hp
    rw [le_div_iff₀ (by linarith)] at hq
    nlinarith only [hq,mul_nonneg (sub_nonneg.mpr ht') hn']
  calc
    _ ≤ factor n k d * ((t:ℝ)+2)^d * (error K (k+1) j)^d :=
      mul_le_mul_of_nonneg_right hnum (pow_nonneg hn' _)
    _ = factor n k d * (((t:ℝ)+2)*error K (k+1) j)^d := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (by positivity) hn') hmul _) (by positivity)

end Library.Rounding

end FixedXC
