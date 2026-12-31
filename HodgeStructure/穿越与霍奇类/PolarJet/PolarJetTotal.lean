import PolarJetPrimitive

namespace PolarJet

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {E : Atlas I V} {a : R} {p m : ℕ}

theorem split_corr (E : Atlas I V) (x : V) (A B : List I) :
    corr E x (B ++ A) = route E.h (corr E x A) B := by
  induction B with
  | nil => rfl
  | cons i L ih => rw [List.cons_append,corr,ih,route]

theorem tail_denominator (S : Submodule R V) (E : Atlas I V)
    (x : V) (A B : List I) (j : I)
    (h : a^m • corr E x A ∈ S) (len : B.length ≤ p)
    (H : ∀ i ∈ B, Nonempty (Change S a p (E.h i)))
    (P : Change S a p (E.r j)) :
    a^(bound m p) • proj E x (j :: (B ++ A)) ∈ S := by
  have aux (T : List I) (g : ∀ i ∈ T, Nonempty (Change S a p (E.h i))) :
      a^(m+2*p*T.length) • route E.h (corr E x A) T ∈ S := by
    induction T with
    | nil => simpa [route] using h
    | cons i L ih =>
      obtain ⟨c⟩ := g i (List.mem_cons_self ..)
      rw [route,List.length_cons,Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
      exact one_change c (ih (fun t ht => g t (List.mem_cons_of_mem _ ht)))
  rw [proj,split_corr]
  apply increase S (one_change P (aux B H))
  have hi := Nat.mul_le_mul_left (2*p) len
  unfold bound
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem tail_bound (S : Submodule R V) (F : Depth E) (x : V)
    (hx : x ∈ F.layer (p+1)) (A B : List I) (j : I)
    (h : a^m • corr E x A ∈ S)
    (H : ∀ i ∈ B, Nonempty (Change S a p (E.h i)))
    (P : Change S a p (E.r j)) :
    a^(bound m p) • proj E x (j :: (B ++ A)) ∈ S := by
  by_cases len : B.length ≤ p
  · exact tail_denominator S E x A B j h len H P
  · have hl : p+1 < (j::(B++A)).length := by
      rw [List.length_cons,List.length_append]
      omega
    rw [proj_zero F hx hl,smul_zero]
    exact S.zero_mem

theorem tail_numerator (S K : Submodule R V) (F : Depth E) (x : V)
    (hx : x ∈ F.layer (p+1)) (A B : List I) (j : I)
    (h : a^m • corr E x A ∈ S)
    (H : ∀ i ∈ B, Nonempty (Change S a p (E.h i)))
    (P : Change S a p (E.r j)) (keep : Preserves E K.toAddSubgroup) (base : x ∈ K) :
    a^(bound m p) • proj E x (j :: (B ++ A)) ∈ S ⊓ K :=
  ⟨tail_bound S F x hx A B j h H P,K.smul_mem _ (keep_proj keep base _)⟩

end PolarJet
