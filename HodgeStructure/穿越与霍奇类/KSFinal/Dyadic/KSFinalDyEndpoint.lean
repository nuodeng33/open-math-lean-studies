import KSFinalDyLevels

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead


variable {a b d : ℕ} {c : ℤ}

abbrev admitted (a b : ℕ) (c : ℤ) (T : Tree (Level a) d) :=
  legal (weight a) (modulus a) 1 (2^b) c T

abbrev subdata (a b : ℕ) (c : ℤ) (T : Tree (Level a) d) :=
  proper (weight a) (modulus a) 1 (2^b) c T

abbrev assembled (a b d : ℕ) (c : ℤ) :=
  available (weight a) (modulus a) 1 (2^b) d c

theorem divides (hh : b*d≤a) : (2^b)^d ∣ (2:ℕ)^a := by
  rw [← pow_mul]
  exact pow_dvd_pow _ hh

theorem all_layers (hd : 0<d) (hh : b*d≤a)
    {T : Tree (Level a) d} (ht : admitted a b c T) :
    T∈assembled a b d c ↔ (2:ℤ)^b∣value T := by
  have he := plus _ (upper a) (top_weight a) c (show 0<(2:ℕ)^b by positivity)
    hd (divides hh) T ht
  rw [digit_formula] at he
  simpa only [assembled,modulus,Int.natCast_pow,Nat.cast_ofNat] using he

theorem three_layers (hd : 0<d) {T : Tree (Level a) d} (ht : admitted a b c T)
    (hr : (2:ℤ)^b∣value T) :
    ∃ U V R : Tree (Level a) d, subdata a b c U ∧ subdata a b c V ∧
      subdata a b c R ∧ T=U+V+R := by
  apply three_tree (weight a) (upper a) (top_weight a) hd ht
  simpa only [digit_formula,Int.natCast_pow,Nat.cast_ofNat] using hr

theorem quotient (hd : 0<d) (hh : b*d≤a)
    {T U : Tree (Level a) d} (ht : admitted a b c T) (hu : admitted a b c U) :
    T-U∈assembled a b d c ↔ (2:ℤ)^b∣value T-value U := by
  rw [all_layers hd hh (legal_sub _ ht hu),← digit_formula,map_sub,Pi.sub_apply,eval_sub,
    digit_formula,digit_formula]

theorem representatives (a b d : ℕ) (c z : ℤ) :
    ∃ T : Tree (Level a) d, admitted a b c T ∧ value T=z := by
  obtain ⟨T,ht,hz⟩ := represent (weight a) (upper a) (top_weight a) d (2^b) 1 c (modulus a) z
  exact ⟨T,ht,(digit_formula T).symm.trans hz⟩

theorem lift_independent (hd : 0<d) (hh : b*d≤a) (c : ℤ)
    {T U : Tree (Level a) d} (ht : same T U) :
    T-U∈assembled a b d c := by
  rw [all_layers hd hh (same_legal ht c _),← digit_formula,map_sub,Pi.sub_apply,
    eval_sub,digit_formula,digit_formula,same_value ht,sub_self]
  exact dvd_zero _

def block (d : ℕ) (j : Fin (a+1)) : Tree (Level a) d := fun _ => plant (some j) 1

theorem block_val (d : ℕ) (j : Fin (a+1)) :
    value (block d j) = 2^(a-j.val) := by
  rw [← digit_formula,gather_eval,charge]
  simp only [block,plant,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,weight_eval]

theorem block_visible (hd : 0<d) (hh : b*d≤a) (c : ℤ) (j : Fin (a+1)) :
    block d j∈assembled a b d c ↔ b≤a-j.val := by
  have ht : admitted a b c (block d j) := flat_legal _ _
  rw [all_layers hd hh ht,block_val]
  exact_mod_cast Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)

theorem top_missing (hd : 0<d) (hb : 0<b) (hh : b*d≤a) (c : ℤ) :
    admitted a b c (block d (Fin.last a)) ∧
    block d (Fin.last a)∉assembled a b d c := by
  refine ⟨flat_legal _ _,?_⟩
  rw [block_visible hd hh]
  simp [hb.ne']

theorem self_dual_free (hd : 0<d) (hh : b*d≤a) (c : ℤ)
    (T : Tree (Level a) d) (ht : ∀ i j, T i (some j)=0) :
    T∈assembled a b d c := by
  have he : same T 0 := by intro i j;simp [ht]
  simpa using lift_independent hd hh c he

end Dyadic
end
end KSFinal
