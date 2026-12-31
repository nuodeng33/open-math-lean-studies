import SymSixSingleton

namespace SymCost
open Finset

variable {r D k : ℕ} {w : Common 6 3 r D k}

def entry (w : Common 6 3 r D k) :=
  univ.filter (fun j => firstHalf ∈ w.active j)

def times (w : Common 6 3 r D k) (a : ℕ) :=
   #((entry w).filter (fun j => positives (w.row j)=a))

theorem first_card : firstHalf ∈ cloud 6 3 := cloud_iff.mpr (by decide)

theorem cycle_sum (w : Common 6 3 r D k) :
    ∑ j ∈ entry w, ∑ i,w.row j i = 0 := by
  rw [sum_comm]
  unfold entry
  simp_rw [w.hits firstHalf first_card]
  rw [← mul_sum,vector_sum,univ_inter,cloud_iff.mp first_card,card_univ,Fintype.card_fin]
  norm_num

theorem entry_size (w : Common 6 3 r D k) (hb : ∀ j, Binary (w.row j)) :
    #(entry w)%2 = r%2 := by
  have hh : mass (entry w) w.row 0 = r := by
    rw [mass,entry,w.hits firstHalf first_card]
    simp [vector,firstHalf]
  have he := hits (entry w) w.row (fun i _ => hb i) _ hh
  omega

theorem site_balance (hb : ∀ j, Binary (w.row j)) (hs : ∀ j, Single (w.row j)) :
    times w 5*8+times w 6*10=times w 0*2+#(entry w)*4 := by
  have he := sum_congr (s₁:=entry w) rfl (fun i _ => site_sum (hs i) (hb i))
  rw [cycle_sum w,sum_sub_distrib,sum_sub_distrib,sum_add_distrib] at he
  simp only [← sum_filter,sum_const,nsmul_eq_mul] at he
  unfold times
  have hh : (#((entry w).filter (fun j => positives (w.row j)=5)):ℚ)*8+
      (#((entry w).filter (fun j => positives (w.row j)=6)):ℚ)*10=
      (#((entry w).filter (fun j => positives (w.row j)=0)):ℚ)*2+(#(entry w):ℚ)*4 := by
    linarith only [he]
  exact_mod_cast hh

theorem site_need (hb : ∀ j, Binary (w.row j)) (hs : ∀ j, Single (w.row j)) :
    6*r+2*times w 0+2*times w 6 ≤ 2*k := by
  have hh := sum_le_sum (s:=entry w) (fun i _ => site_charge (hs i) (hb i))
  have ht : (∑ j ∈ entry w,score (w.row j) firstHalf) = 6*(r:ℚ) := by
    simpa [entry] using target_charge w first_card
  rw [ht,sum_sub_distrib,sum_sub_distrib] at hh
  simp only [← sum_filter,sum_const,nsmul_eq_mul] at hh
  have hk : (#(entry w):ℚ) ≤ k := by exact_mod_cast w.grade _ first_card
  have hu : 6*(r:ℚ)+2*times w 0+2*times w 6 ≤ 2*k := by
    unfold times;linarith only [hk,hh]
  exact_mod_cast hu

theorem site_floor (hw : Uniform w) (hb : ∀ j, Binary (w.row j))
    (hs : ∀ j, Single (w.row j)) (ho : r%2=1) :
    #(population w Spike)+4≤2*D ∧ 3*r+2 ≤ k := by
  let A := population w (fun x => positives x=0)
  let B := population w (fun x => positives x=6)
  have hA : times w 0 ≤ #A :=
    card_le_card (fun i hi => mem_population.mpr (mem_filter.mp hi).2)
  have hB : times w 6 ≤ #B :=
    card_le_card (fun i hi => mem_population.mpr (mem_filter.mp hi).2)
  have he : #A=#B := extreme_even hw hb
  have hsum := site_balance hb hs
  have hn := entry_size w hb
  have hh := site_need hb hs
  have hf : 2 ≤ times w 0 ∨ 2 ≤ times w 6 := by
    by_contra! h
    rcases (show times w 6=0 ∨ times w 6=1 by omega) with h|h <;> omega
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro i hi hj
    have hu : positives (w.row i)=0 := mem_population.mp hi
    have hv : positives (w.row i)=6 := mem_population.mp hj
    omega
  have hsd : Disjoint (population w Spike) (A ∪ B) := by
    apply disjoint_left.mpr
    intro i hi hj
    apply (mem_population.mp hi).2
    apply extreme_plain (hb i)
    rcases mem_union.mp hj with h|h
    · exact Or.inl (mem_population.mp h)
    · exact Or.inr (mem_population.mp h)
  have hsize := card_le_univ (population w Spike ∪ (A ∪ B))
  rw [card_union_of_disjoint hsd,card_union_of_disjoint hd,Fintype.card_fin] at hsize
  omega

end SymCost
