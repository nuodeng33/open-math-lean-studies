import KSFinalDySpectrum
import Mathlib.Data.Fintype.BigOperators

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


open Letter

/-- Exactly one order-two slot. All remaining slots carry a sign,
    a level and an exponent within that level. -/
abbrev Labels (a : ℕ) := Option (Σ e : Fin (a+1), Bool × Fin (2^e.val))

def token {a : ℕ} : Labels a → Letter
  | none => half
  | some ⟨e,b,j⟩ => node b e.val j.val

theorem tokens {a : ℕ} (x : Letter) (h : live a x) : ∃ p : Labels a, token p=x := by
  cases x with
  | half => exact ⟨none,rfl⟩
  | node b e j =>
    obtain ⟨he,hj⟩ := h
    exact ⟨some ⟨⟨e,by omega⟩,b,⟨j,hj⟩⟩,rfl⟩

theorem size_labels (a : ℕ) : Fintype.card (Labels a)=2^(a+2)-1 := by
  have he := geom_sum_mul_add (1:ℕ) (a+1)
  simp only [mul_one] at he
  change (∑ i∈Finset.range (a+1), 2^i)+1=2^(a+1) at he
  simp only [Labels,Fintype.card_option,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,← Finset.mul_sum,Fin.sum_univ_eq_sum_range]
  rw [pow_succ (2:ℕ) (a+1)]
  omega

def index {a : ℕ} (p : Labels a) : Fin (2^(a+2)-1) :=
  ⟨(entry a (token p) % 2^(a+2) - 1).toNat, by
    have hn : ¬(2:ℤ)^(a+2) ∣ entry a (token p) := by
      simpa using entry_not_zero (a:=a) 1 (by decide) (token p)
    have hp : (0:ℤ)<2^(a+2) := by positivity
    have hd := Int.emod_nonneg (entry a (token p)) hp.ne'
    have hu := Int.emod_lt_of_pos (entry a (token p)) hp
    have hv : (2:ℤ)^(a+2)=((2^(a+2):ℕ):ℤ) := by push_cast;rfl
    rw [Int.dvd_iff_emod_eq_zero] at hn
    omega⟩

theorem exact_index (a : ℕ) : Function.Bijective (index (a:=a)) := by
  rw [Fintype.bijective_iff_surjective_and_card,size_labels,Fintype.card_fin]
  refine ⟨?_,rfl⟩
  intro k
  let v := (k.val:ℤ)+1
  have h0 : 0<v := by unfold v;omega
  have h1 : v<2^(a+2) := by
    have hh : k.val+1<2^(a+2) := by omega
    unfold v
    exact_mod_cast hh
  have hv : ¬(2:ℤ)^(a+2)∣v := by
    rw [Int.dvd_iff_emod_eq_zero,Int.emod_eq_of_lt h0.le h1]
    omega
  obtain ⟨x,hx,he⟩ := covers a v hv
  obtain ⟨p,rfl⟩ := tokens x hx
  obtain ⟨d,hd⟩ := he
  have hr : entry a (token p) = v+2^(a+2)*(-d) := by rw [mul_neg];omega
  refine ⟨p,Fin.ext ?_⟩
  change (entry a (token p) % 2^(a+2)-1).toNat=k.val
  rw [hr,Int.add_mul_emod_self_left,Int.emod_eq_of_lt h0.le h1]
  unfold v
  omega

end Fermat

end Dyadic
end
end KSFinal
