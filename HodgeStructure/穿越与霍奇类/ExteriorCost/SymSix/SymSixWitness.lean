import SymSixEquality

namespace SymCost

open Finset

def OnlySingle (x : Vec 6) : Prop := Binary x ∧ Single x

theorem flank_rows : ∀ A ∈ flanks, OnlySingle (vector A) := by
  intro A hA
  refine ⟨sign_bin _,?_⟩
  rcases mem_union.mp hA with h|h
  · obtain ⟨i,hi⟩ := card_eq_one.mp (cloud_iff.mp h)
    exact ⟨-1,i,fun j e => by simp [vector,hi,e]⟩
  · obtain ⟨i,hi⟩ := card_eq_one.mp
      (show #Aᶜ=1 by rw [card_compl,Fintype.card_fin,cloud_iff.mp h])
    exact ⟨1,i,fun j e => by
      have he : j ∈ A := by
        by_contra h
        have := mem_compl.mpr h
        simp [hi,e] at this
      simp [vector,he]⟩

def firstThree : Finset (Point 6) := {{0},{1},{2}}

theorem binary_one : WithRows OnlySingle 1 8 5 := by
  have h : firstThree ⊆ flanks := by
    simp only [firstThree,insert_subset_iff,singleton_subset_iff,flanks,mem_union,cloud_iff]
    decide
  refine with_labels (t:=2) closed_flanks (by rw [flank_size]) h (by decide)
    (by decide) flank_rows ?_
  intro _
  exact ⟨⟨fun i => Or.inl rfl,1,0,fun _ _ => rfl⟩,⟨fun i => Or.inr rfl,-1,0,fun _ _ => rfl⟩⟩

theorem binary_two : WithRows OnlySingle 2 6 6 := by
  have h : rows_two ⊆ flanks := by
    simp only [rows_two,insert_subset_iff,singleton_subset_iff,flanks,mem_union,cloud_iff]
    decide
  exact with_labels (t:=0) closed_flanks (by rw [flank_size]) h
    (by decide) (by decide) flank_rows (fun h => (by omega))

def almost : Finset (Point 6) :=
  {{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{1,2,3},{1,2,4},{1,2,5}}

theorem binary_three : WithRows Binary 3 10 9 := by
  have h : almost ⊆ cloud 6 3 := by
    simp only [almost,insert_subset_iff,singleton_subset_iff,cloud_iff]
    decide
  exact with_labels (t:=0) closed_centre (by rw [cloud_size];decide) h
    (by decide) (by decide) (fun A _ => sign_bin A) (fun h => (by omega))

theorem binary_four : WithRows Binary 4 10 10 := by
  have h : rows_four ⊆ cloud 6 3 := by
    simp only [rows_four,insert_subset_iff,singleton_subset_iff,cloud_iff]
    decide
  exact with_labels (t:=0) closed_centre (by rw [cloud_size];decide) h
    (by decide) (by decide) (fun A _ => sign_bin A) (fun h => (by omega))

theorem base_restricted : ∃ w : Common 6 3 1 8 5, Restricted w := by
  obtain ⟨w,hw,hj⟩ := seed_with binary_one
  exact ⟨w,hw,fun i => (hj i).1,fun L h => by omega⟩

theorem three_restricted : ∃ w : Common 6 3 3 14 11, Restricted w := by
  obtain ⟨w,hw,hj⟩ := seed_with (with_sum binary_one binary_two)
  refine ⟨w,hw,fun i => (hj i).1,?_⟩
  intro L h hL
  have he : population w Central=∅ := by
    ext i
    simp only [mem_population]
    exact iff_of_false (single_noncentral (hj i).2) (notMem_empty _)
  rw [he,card_empty] at hL
  omega

theorem seven_restricted : ∃ w : Common 6 3 7 20 19, Restricted w := by
  obtain ⟨w,hw,hj⟩ := seed_with (with_sum binary_three binary_four)
  refine ⟨w,hw,hj,?_⟩
  intro L h _ _
  rw [show L=2 by omega]
  exact ⟨19,le_rfl,(second_hole _).mpr rfl⟩

def RestrictedSharp (r m n : ℕ) : Prop :=
  (∃ w : Common 6 3 r m n, Restricted w) ∧
  ∀ {D k} {w : Common 6 3 r D k}, Restricted w → k%2=r%2 → LexMin D k m n

theorem six_switch :
    RestrictedSharp 1 8 5 ∧ RestrictedSharp 3 14 11 ∧ RestrictedSharp 4 10 10 ∧
    RestrictedSharp 7 20 19 ∧ Sharp 3 10 7 ∧ Sharp 7 20 17 :=
  ⟨⟨base_restricted,fun hw _ => class_one hw⟩,⟨three_restricted,fun hw _ => class_three hw⟩,
   ⟨sat_restricted 1,fun hw _ => common_zero (a:=1) hw.stable⟩,
   ⟨seven_restricted,fun hw _ => class_seven hw⟩,optimum_three 0,optimum_three 1⟩

end SymCost
