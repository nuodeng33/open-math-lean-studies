import KSFinalRnExact

namespace KSFinal
noncomputable section
namespace Rounding
open SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

variable {r : ℕ} {W : Tag r→Word}

theorem exposed (h : Team r W) (i j : Tag r) :
    quote (tariff _ (shade_valid j)) (W i)=if i=j then 0 else 1 := by
  rw [tariff_value,h.price_one]
  split <;> simp

theorem shorter_data (h : Team r W) : Data (Build (r+2)) W := by
  refine ⟨h.one,h.compact,?_,fun j => ⟨_,fun i => exposed h i j⟩⟩
  intro i
  have he := h.price (I:=Finset.univ.erase i) (Finset.notMem_erase i _)
  have hn : (Finset.univ.erase i).card=r+1 := by simp
  rw [hn] at he
  exact he.1

theorem average_read (h : Team r W) (i : Tag r) :
    quote (mix (fun j : Tag r => tariff _ (shade_valid j)) Finset.univ Finset.univ_nonempty) (W i)
      =((r:ℝ)+1)/((r:ℝ)+2) := by
  rw [quote_mix,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hh : (∑ j∈Finset.univ.erase i, quote (tariff _ (shade_valid j)) (W i))=
      ∑ _j∈Finset.univ.erase i,(1:ℝ) :=
    Finset.sum_congr rfl fun j hj =>
      (exposed h i j).trans (ite_eq_right (Finset.mem_erase.mp hj).1.symm)
  rw [hh,exposed h]
  simp [Tag]
  ring

theorem threshold_single (h : Team r W) (ε : ℝ) :
    (∃ p : Price (r+2), ∀ i : Tag r, close p ε (W i) 1) ↔ 1/((r:ℝ)+2)≤ε := by
  constructor
  · rintro ⟨p,hp⟩
    have hh := bound (S:=W) (n:=fun _ => 1) (I:=Finset.univ) (fun i _ => hp i)
    have hx := allowed p h.compact
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      mul_one,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hh hx
    apply (div_le_iff₀ (by positivity : (0:ℝ)<r+2)).mpr
    linarith
  intro he
  refine ⟨mix (fun j : Tag r => tariff _ (shade_valid j)) Finset.univ Finset.univ_nonempty,?_⟩
  intro i
  rw [close,average_read h,Nat.cast_one]
  have h0 : ((r:ℝ)+1)/(r+2)+1/(r+2)=1 := by
    rw [← add_div,show (r:ℝ)+1+1=r+2 by ring,div_self (by positivity)]
  linarith

end Rounding
end
end KSFinal
