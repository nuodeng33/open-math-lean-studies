import SymSixSeed

namespace SymCost

open Finset

def flanks := cloud 6 1 ∪ cloud 6 5
def oddLevels := cloud 6 3 ∪ flanks
def Closed (L : Finset (Point 6)) := (∀ A : Point 6, A ∈ L ↔ Aᶜ ∈ L) ∧
   ∀ (A : Point 6) (σ : Equiv.Perm (Fin 6)), A ∈ L ↔ A.map σ.toEmbedding ∈ L

theorem closed_centre : Closed (cloud 6 3) :=
  ⟨by intro A;rw [cloud_iff,cloud_iff,card_compl,Fintype.card_fin];omega,
   by intros;simp⟩

theorem closed_flanks : Closed flanks :=
  ⟨by intro A;simp [flanks,card_compl];have h : #A≤6 := by simpa using card_le_univ A
      omega,
   by intros;simp [flanks]⟩

theorem closed_odd : Closed oddLevels := by
  constructor
  · intro A
    rw [oddLevels,mem_union,mem_union,← closed_centre.1,← closed_flanks.1]
  · intro A σ
    rw [oddLevels,mem_union,mem_union,← closed_centre.2,← closed_flanks.2]

theorem flank_size : #flanks=12 := by
  have h : Disjoint (cloud 6 1) (cloud 6 5) :=
    disjoint_left.mpr fun _ h₁ h₂ => by
      rw [cloud_iff] at h₁ h₂
      omega
  rw [flanks,card_union_of_disjoint h,cloud_size,cloud_size]
  decide

theorem odd_size : #oddLevels=32 := by
  have h : Disjoint (cloud 6 3) flanks := by
    apply disjoint_left.mpr
    intro A h₁ h₂
    simp [flanks] at h₁ h₂
    omega
  rw [oddLevels,card_union_of_disjoint h,flank_size,cloud_size]
  decide

def compMap : Point 6 ≃ Point 6 := ⟨(fun S => Sᶜ),(fun S => Sᶜ),compl_compl,compl_compl⟩

variable {L J : Finset (Point 6)} {r D k : ℕ}

theorem with_labels {t : ℕ} {Q : Vec 6 → Prop}
    (hl : Closed L) (hD : #L+2*t=2*D) (hs : J ⊆ L) (hk : #J+t=k)
    (he : ∀ i, 2*#(J.filter fun A => i ∈ A) + 2*t + (if i ∈ firstHalf then 0 else r)
      = k + if i ∈ firstHalf then r else 0)
    (hQ : ∀ A ∈ L, Q (vector A))
    (h₀ : 0<t → Q (fun _ => 1) ∧ Q (fun _ => -1)) : WithRows Q r D k := by
  let p := fun A => A ∈ L
  have hfilter : J.filter p = J := by rw [filter_mem_eq_inter,inter_eq_left.mpr hs]
  let E := fun i : ↥L => vector i.val
  have hcount (i : Fin 6) : (∑ A ∈ J, vector A i)+t = (r:ℚ)*vector firstHalf i := by
    have hh := mass_eq J (fun A => vector A) (fun A _ => sign_bin A) i
    have hocc : occurrences J (fun A => vector A) i 1 = #(J.filter fun A => i ∈ A) := by
      unfold occurrences
      congr 1
      ext A
      by_cases hi : i ∈ A <;> norm_num [vector,hi]
    rw [hocc] at hh
    change mass J (fun A => vector A) i + t = _
    rw [hh]
    have ht : 2*(#(J.filter fun A => i ∈ A):ℚ) + 2*t + (if i ∈ firstHalf then 0 else (r:ℚ))
      = k + if i ∈ firstHalf then (r:ℚ) else 0 := by exact_mod_cast he i
    have hkt : (#J:ℚ)+t=k := by exact_mod_cast hk
    by_cases hi : i ∈ firstHalf <;> simp [vector,hi] at ht ⊢ <;> linarith only [hkt,ht]
  let E' : Fin t ⊕ Fin t → Vec 6 := Sum.elim (fun _ _ => 1) (fun _ _ => -1)
  let C : Finset (Fin t ⊕ Fin t) := (univ : Finset (Fin t)).disjSum ∅
  refine ⟨↥L ⊕ (Fin t ⊕ Fin t),inferInstance,
    ⟨?_,Sum.elim E E',?_,?_,?_,(J.subtype p).disjSum C,?_,?_⟩,?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]
    omega
  · rintro (A|i|i) j
    · rcases sign_bin A.val j with h|h <;> simp [E,h]
    · norm_num [E']
    · norm_num [E']
  · intro σ
    let g : Equiv.Perm ↥L :=
      Equiv.subtypeEquiv σ.symm.finsetCongr (fun A => hl.2 A σ.symm)
    refine ⟨Equiv.sumCongr g (Equiv.refl _),?_⟩
    rintro (j|i|i)
    · exact (sign_perm j.val σ).symm
    · rfl
    · rfl
  · let g : Equiv.Perm ↥L := Equiv.subtypeEquiv compMap hl.1
    refine ⟨Equiv.sumCongr g (Equiv.sumComm _ _),?_⟩
    rintro (j|i|i)
    · exact flip_vector j.val
    · rfl
    · change (fun _ : Fin 6 => (1:ℚ)) = -(fun _ => -1)
      ext;simp
  · rw [card_disjSum,card_subtype,hfilter]
    simpa [C] using hk
  · intro i
    have hu := sum_subtype_eq_sum_filter (s:=J) (p:=p) (fun A => vector A i)
    rw [hfilter] at hu
    rw [sum_disjSum]
    simp only [C,sum_disjSum,E,E',Sum.elim_inl,Sum.elim_inr,card_empty,Nat.cast_zero,zero_mul,add_zero,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [hu,hcount]
  · rintro (j|i|i)
    · exact hQ j.val j.property
    · exact (h₀ (Nat.zero_lt_of_lt i.isLt)).1
    · exact (h₀ (Nat.zero_lt_of_lt i.isLt)).2

theorem from_labels (hl : Closed L) (hD : #L=2*D) (hs : J ⊆ L) (hk : #J=k)
    (he : ∀ i, 2*#(J.filter fun A => i ∈ A) + (if i ∈ firstHalf then 0 else r)
      = k + if i ∈ firstHalf then r else 0) : Possible r D k := by
  obtain ⟨α,f,x,_⟩ := with_labels (Q:=fun _ => True) (t:=0) (r:=r) (D:=D) (k:=k)
    hl (by simpa using hD) hs hk (by simpa using he) (fun _ _ => trivial)
    (fun _ => ⟨trivial,trivial⟩)
  exact ⟨α,f,⟨x⟩⟩

end SymCost
