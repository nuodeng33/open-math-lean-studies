import ParityWitness

namespace BitWindows.Binary

variable {J : Type*} [Fintype J] [DecidableEq J]

def point (a : J) : Vec (Option J) := unit (some a)
def last (J : Type*) [DecidableEq J] : Vec (Option J) := unit none

noncomputable def rest (a b : J) : List (Vec (Option J)) :=
  (((Finset.univ.erase a).erase b).toList.map point)

noncomputable def face (a b : J) (u v : Vec (Option J)) : Vec (Option J) → ℤ :=
  (system (Option J)).mon (u::v::rest a b)

theorem lowBit (a : J) (x : Vec (Option J)) :
    (system (Option J)).bit (point a) x = read (x (some a)) := get _ _

theorem lastBit (x : Vec (Option J)) :
    (system (Option J)).bit (last J) x = read (x none) := get _ _

theorem shape (a b : J) (hab : a ≠ b) (u v : Vec (Option J)) :
    (system (Option J)).Test (Fintype.card J) (face a b u v) := by
  refine ⟨u::v::rest a b,?_,(system _).subsetMon (l := u::v::rest a b) (fun _ it => it)⟩
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  simp only [List.length_cons,rest,List.length_map,Finset.length_toList,
    Finset.card_erase_of_mem hb,Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]
  have hs := Finset.card_pos.mpr (show (Finset.univ.erase a).Nonempty from ⟨b,hb⟩)
  rw [Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ] at hs
  omega

theorem rectified (a b : J) (x : Vec (Option J))
    (h : ∀ i, i ≠ a → i ≠ b → x (some i) = 1) :
    (system (Option J)).mon (rest a b) x = 1 := by
  unfold Bits.mon
  apply List.prod_eq_one
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
  simp only [Finset.mem_toList,Finset.mem_erase] at hi
  exact (lowBit i x).trans ((congrArg read (h i hi.2.1 hi.1)).trans oneRead)

theorem stable (t : List (Vec (Option J)))
    (ht : ∀ u ∈ t, ∃ i : J, u = point i) :
    fixed ((system (Option J)).mon t) (pole J) := by
  intro x
  apply (system _).subsetMon (m := t) (fun _ it => it)
  intro u hu
  obtain ⟨i,rfl⟩ := ht u hu
  rw [lowBit,lowBit]
  exact congrArg read (add_zero _)

theorem original (a b : J) : fixed (face a b (point a) (point b)) (pole J) := by
  apply stable
  intro u hu
  rcases List.mem_cons.mp hu with hu | hu
  · exact ⟨a,hu⟩
  rcases List.mem_cons.mp hu with hu | hu
  · exact ⟨b,hu⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact ⟨i,rfl⟩

theorem binaryMatrix (a b : J) (s : Vec J) :
    face a b (point a) (point b) (low s) =
      if s = (fun _ => 1) then 1 else 0 := by
  by_cases h : s = (fun _ => 1)
  · subst s
    rw [ite_eq_left rfl]
    unfold face Bits.mon
    apply List.prod_eq_one
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have p : ∃ j : J, u = point j := by
      rcases List.mem_cons.mp hu with hu | hu
      · exact ⟨a,hu⟩
      rcases List.mem_cons.mp hu with hu | hu
      · exact ⟨b,hu⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      exact ⟨i,rfl⟩
    obtain ⟨i,rfl⟩ := p
    exact (lowBit _ _).trans oneRead
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hz : s i = 0 := (twoValues _).resolve_right hi
    have hmem : point i ∈ point a::point b::rest a b := by
      by_cases ha : i = a
      · simp [ha]
      by_cases hb : i = b
      · simp [hb]
      have ht : i ∈ ((Finset.univ.erase a).erase b).toList := by simp [ha,hb]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))
    unfold face Bits.mon
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨point i,hmem,?_⟩
    rw [lowBit]
    exact (congrArg read hz).trans zeroRead

theorem chosen (a b : J) : mark (face a b (point a) (point b)) = 1 := by
  unfold mark
  rw [ite_eq_left (original a b)]
  change ∑ s : Vec J, (face a b (point a) (point b) (low s) : F) = 1
  simp only [binaryMatrix,apply_ite (Int.cast : ℤ → F),Int.cast_one,Int.cast_zero,
    Fintype.sum_ite_eq']

theorem linked (a b : J) (u v w : Vec (Option J)) :
    face a b v w - face a b (u+v) w - face a b u v + face a b u (v+w) = 0 := by
  funext x
  simp only [face,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,Bits.cons,Bits.xor]
  ring

end BitWindows.Binary
