import KSFinalMsExactLoss

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}


theorem vanishing (u : I→ℚ) (hu : ∀ i, u i≠0)
    (x : Tensors I n) (h : fixed u x)
    (hc : ∀ p q, p≠q → contract u p q x=0) :
    allMoves x=(n:ℚ)*size x := by
  have he (p q : Fin n) : compose u p q x=if p=q then x else 0 := by
    by_cases hp : p=q
    · subst q;rw [same_slot u hu,ite_eq_left rfl]
    rw [ite_eq_right hp]
    funext t
    simp [other_slot u p q hp x t,hc p q hp]
  rw [← exchange_size,exchange_rule u x h]
  simp only [he,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℚ,dot_scale,size]

theorem rational_step (u : I→ℚ) (hu : ∀ i, u i≠0) (k : I)
    (x : Tensors I n) (h : fixed u x) (hz : x≠0)
    (hn : n%2=1) (hd : Fintype.card I<n) (r : ℕ)
    (hr : n=Fintype.card I+2*r) :
    ∃ p q : Fin n, p≠q ∧ contract u p q x≠0 := by
  have hd' : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨k⟩
  let m := 2*(r/Fintype.card I)+1
  let l := r%Fintype.card I
  have hl : l≤Fintype.card I := (Nat.mod_lt _ hd').le
  have hm : m%2=1 := by unfold m;omega
  have hv : n=Fintype.card I*m+2*l := by
    calc
      n = Fintype.card I + 2*(r%Fintype.card I+Fintype.card I*(r/Fintype.card I)) :=
        by rw [Nat.mod_add_div,hr]
      _ = _ := by unfold m l;ring
  have h1 := lower_moves x (support u hu x h hn) m l hm hl hv
  have h2 := mul_pos (tail_positive _ _ _ _ hm hl hv hd)
    (lt_of_le_of_ne (size_nonneg x) (fun he => hz (size_zero x he.symm)))
  by_contra hh
  have he := vanishing u hu x h
    (fun p q hp => Classical.byContradiction fun hc => hh ⟨p,q,hp,hc⟩)
  rw [he] at h1
  linarith

end Mass
end
end KSFinal
