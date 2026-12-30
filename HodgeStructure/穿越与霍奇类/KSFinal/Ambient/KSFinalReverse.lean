import KSFinalAdjTrace

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable (F : Family K I A) (J : Adjoint K A) (hf : ∀ i, J.ρ (F.E i) = F.E i)


def revSign (K : Type*) [Field K] (k : ℕ) := (-1 : K)^(k*(k-1)/2)

theorem revSign_sq (k : ℕ) : revSign K k * revSign K k = 1 := by
  rw [revSign, ← mul_pow,neg_mul_neg,one_mul,one_pow]

include hf

theorem word_rev (l : List I) (hl : l.Nodup) :
    J.ρ (F.letters l).val = revSign K l.length • (F.letters l).val := by
  induction l with
  | nil =>
    have h1 : J.ρ 1 = 1 := by
      have h := J.reverse (1 : A) (J.ρ 1)
      rw [one_mul,J.involutive,one_mul] at h
      exact h.symm
    simp [letters_nil,revSign,h1]
  | cons i l ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    have hlen : (l.length+1)*(l.length+1-1)/2 = l.length*(l.length-1)/2+l.length := by
      have h : (l.length + 1) * l.length =
          2*l.length + l.length*(l.length-1) := by
        cases l with
        | nil => simp
        | cons a xs => simp only [List.length_cons,Nat.add_sub_cancel]; ring
      rw [Nat.add_sub_cancel,h]
      omega
    rw [F.letters_cons, J.reverse,hf,ih ht,smul_mul_assoc,F.letters_swap i l hi,
      smul_smul,List.length_cons,revSign,revSign,hlen,pow_add]

theorem reverse_word (s : Finset I) :
    J.ρ (F.word s).val = revSign K s.card • (F.word s).val := by
  rw [word,F.word_rev J hf _ s.nodup_toList,Finset.length_toList]

theorem reverse_commutes (z : F.Z) : J.ρ z.val ∈ F.Z := by
  rw [F.mem_Z]
  intro i
  rw [← F.τ_adjoint J hf i, (F.mem_Z z.val).mp z.property]

def centerAdj (hf : ∀ i, J.ρ (F.E i) = F.E i) : Adjoint K F.Z where
  ρ :=
    { toFun := fun z : F.Z => (⟨J.ρ z.val, F.reverse_commutes J hf z⟩ : F.Z)
      map_add' := fun x y => Subtype.ext (map_add J.ρ x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul J.ρ c x.val) }
  involutive x := Subtype.ext (J.involutive x.val)
  reverse x y := by
    apply Subtype.ext
    exact J.reverse x.val y.val

theorem center_adj_word (s : Finset I) (z : F.Z) :
    J.ρ ((F.word s).val * z.val) =
      revSign K s.card • ((F.word s).val * ((F.centerAdj J hf).ρ z).val) := by
  rw [J.reverse,F.reverse_word J hf,mul_smul_comm]
  have hz := F.reverse_commutes J hf z
  rw [word,← F.commute_letters _ (fun i => (F.τ_fixed i _).mp ((F.mem_Z _).mp hz i))]
  rfl

end Family
end
end KSFinal
