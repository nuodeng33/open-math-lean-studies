import FermatTateThirteen

namespace FermatTate
noncomputable section

theorem signal_one {B : ℚ} (h : 1 ≤ B) : Detect B := by
  refine ⟨1,fun _ => 1,fun _ => 1,?_,?_,?_,?_⟩
  · simp
  · simpa
  · exact ⟨1,by simp⟩
  · simp

theorem model_small (p q : ℕ) (h1 : 11 ≤ p) (h2 : p ≤ 19) (h3 : q < 5)
    (h4 : q = 4 → p ≤ 13) : Profile p {q} := by
  have A : (1:ℚ)/3 ≤ cap p := by
    exact le_trans (by norm_num [cap]) (cap_decreases (r:=p) (p:=19) (by omega) h2)
  refine ⟨fun _ => 1/6,signal_one (by norm_num [Weight]),fun _ => by linarith,
    ?_,?_,?_,?_,?_⟩
  · intro h i
    have B : (1:ℚ)/2 ≤ cap p := by
      exact le_trans (by norm_num [cap]) (cap_decreases (r:=p) (p:=13)
        (by omega) (h4 (Finset.mem_singleton.mp h).symm))
    linarith
  · intro r hr hr5
    rw [Finset.mem_singleton.mp hr] at hr5
    omega
  · intro he
    omega
  · intro _ he
    have := Finset.mem_singleton.mp he
    omega
  · intro he
    omega

theorem four_rows : Paired 4 2 (cap 11) := by
  refine ⟨fun _ => 1/2, ?_,?_⟩
  · refine ⟨by norm_num,fun _ => by norm_num [cap],
      fun i => if i = 0 then 1/2 else -1/2,?_,?_,0,1,?_⟩
    · intro i
      simp only
      split_ifs <;> norm_num
    · intro i j
      simp only
      split_ifs
      · exact ⟨0,by norm_num⟩
      · exact ⟨1,by norm_num⟩
      · exact ⟨-1,by norm_num⟩
      · exact ⟨0,by norm_num⟩
    · norm_num
  · intro i
    by_cases hi : i = 0
    · exact ⟨1, by rw [hi]; decide, rfl⟩
    · exact ⟨0,Ne.symm hi,rfl⟩


theorem model_five : Profile 11 {5} := by
  refine ⟨fun _ => 1/3,signal_one (by norm_num [Weight]),
    fun _ => by norm_num [cap],?_,?_,?_,?_,?_⟩
  · simp
  · intro q hq _
    rw [Finset.mem_singleton.mp hq]
    left
    rw [show Weight (fun _ => 1/3) = 2 by norm_num [Weight]]
    exact four_rows
  · simp
  · simp
  · simp


def Admissible (p q : ℕ) : Prop :=
  Name p ∧ Name q ∧ q < p ∧ q ≤ 5 ∧ p ≤ 19 ∧
    (q = 4 → p ≤ 13) ∧ (q = 5 → p ≤ 11)

def diagonal (p : ℕ) (J K : Labels) : ℤ :=
  if p ∈ J ∧ K = J.erase p then 1 else 0

theorem diagonal_tri : Triangular diagonal := by
  constructor
  · intro p J K h
    unfold diagonal
    split
    next h1 =>
      rcases h with e | e
      · exact (e h1.1).elim
      · exact (e (h1.2 ▸ Finset.Subset.refl _)).elim
    next => rfl
  · intro p J hp
    simp [diagonal,hp]

theorem model_pair (p q : ℕ) (h : Admissible p q) :
    SixWordSupport {{p,q}} := by
  obtain ⟨hp,hq,he,h5,h19,h4,h11⟩ := h
  have hn := (ne_of_lt he).symm
  constructor
  · refine ⟨diagonal,diagonal_tri,?_⟩
    intro a K hwatch hodd
    rw [Finset.sum_singleton] at hodd
    unfold diagonal at hodd
    split at hodd
    next h' =>
      obtain ⟨ha,rfl⟩ := h'
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · have e : ({a,q}:Labels).erase a = {q} := by simp [hn]
        rw [e] at hwatch ⊢
        have hl : 11 ≤ a := by
          rcases hwatch with lo|⟨_,x,y,_⟩
          · exact lo
          · simp only [Finset.mem_singleton] at x y
            omega
        refine ⟨{q},Finset.Subset.refl _,?_,?_⟩
        · intro b hb
          rw [Finset.mem_singleton.mp hb]
          exact hq
        · rcases lt_or_eq_of_le h5 with hl5 | rfl
          · exact model_small a q hl h19 hl5 h4
          · obtain rfl : a = 11 := by have := h11 rfl; omega
            exact model_five
      · rcases hwatch with h1|⟨h1,_⟩ <;> omega
    next =>
      exact (Int.not_odd_zero hodd).elim
  · intro J hJ
    rw [Finset.mem_singleton.mp hJ]
    refine ⟨by simp,?_,?_⟩
    · rw [Finset.card_pair hn]
      decide
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact hp
      · exact hq


theorem codes (n : ℕ) (h : n ∈ thirteen) :
    ∃ p q, Admissible p q ∧ p*q = n := by
  simp only [thirteen,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨4,3,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨5,3,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨5,4,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨7,3,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨7,4,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨11,3,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨7,5,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨13,3,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨11,4,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨17,3,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨13,4,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨11,5,by unfold Admissible Name; decide,rfl⟩
  · exact ⟨19,3,by unfold Admissible Name; decide,rfl⟩

theorem profile_codes (n : ℕ) :
    (∃ (D : Finset Labels) (I : Labels),
      SixWordSupport D ∧ I ∈ D ∧ (∏ q ∈ I, q) = n) ↔ n ∈ thirteen := by
  constructor
  · rintro ⟨D,I,h,hi,rfl⟩
    exact (thirteen_support h I hi).2
  · intro hn
    obtain ⟨p,q,h,rfl⟩ := codes n hn
    have he := (ne_of_lt h.2.2.1).symm
    exact ⟨{{p,q}}, {p,q}, model_pair p q h, Finset.mem_singleton_self _,
      Finset.prod_pair he⟩

end
end FermatTate
