import KSFinalHlQuad

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

theorem piece_sum (r : ℕ) : ∑ i, piece r i = ∑ j, domino r j := by
  let e := fun j : Fin (r+1) => spot r (2*j.val)
  let o := fun j : Fin (r+1) => spot r (2*j.val+1)
  have he (j : Fin r) : piece r j.castSucc.succ = o j.castSucc+e j.succ := by
    have hj := j.isLt
    change (if j.val+1=0 then _ else if j.val+1=r+1 then _ else
      spot r (2*(j.val+1)-1)+spot r (2*(j.val+1))) = _
    rw [ite_eq_right (by omega),ite_eq_right (by omega),
      show 2*(j.val+1)-1=2*j.val+1 by omega]
    rfl
  have h0 : piece r 0=e 0 := by simp [piece,e]
  have h1 : piece r (Fin.last r).succ=o (Fin.last r) := by simp [piece,o]
  have ht : (∑ j, domino r j)=(∑ j,e j)+(∑ j,o j) := by
    rw [← Finset.sum_add_distrib];rfl
  rw [ht,Fin.sum_univ_succ (piece r),h0,Fin.sum_univ_castSucc (fun j => piece r j.succ),
    h1,Fin.sum_univ_succ e,Fin.sum_univ_castSucc o]
  simp only [he,Finset.sum_add_distrib]
  ac_rfl

variable {r : ℕ} {W : Tag r → Word}

theorem Team.one (h : Team r W) (i : Tag r) : Build (r+2) (W i) 1 := (h i).2.1

theorem Team.compact (h : Team r W) :
    Build (r+2) (∑ i, W i) (r+1) := by
  choose V hV using domino_exists r
  have hw := Build.batch_one h.one
  have hv := Build.batch_one (fun i => (hV i).2.1)
  refine same_signal hw.live_all hw.makes hv ?_
  change mapSignal (r+2) (∑ j,V j)=mapSignal (r+2) (∑ i,W i)
  rw [map_sum,map_sum]
  have h1 (j) : mapSignal (r+2) (V j)=domino r j := (hV j).2.2
  have h2 (i) : mapSignal (r+2) (W i)=piece r i := (h i).2.2
  simp only [h1,h2,piece_sum]

theorem Team.price_one (h : Team r W) (i j : Tag r) :
    payoff (shade j) (W i)=if i=j then 0 else 1 := by
  rw [payoff_eq,(h i).2.2,shade_piece]

theorem Team.price (h : Team r W) {I : Finset (Tag r)} {j : Tag r} (hj : j∉I) :
    Best (r+2) (∑ i∈I,W i) I.card := by
  have hb : Build (r+2) (∑ i∈I,W i) I.card := by
    simpa using build_all (S:=W) (I:=I) (n:=fun _ => 1) (a:=r+2) (fun i _ => h.one i)
  apply (optimal hb).mpr
  refine ⟨shade j,shade_valid j,?_⟩
  change payoff (shade j) (∑ i∈I,W i)=(I.card:ℤ)
  rw [map_sum]
  have he (i) (hi : i∈I) : payoff (shade j) (W i)=1 := by
    rw [h.price_one,ite_eq_right (show i≠j by rintro rfl;contradiction)]
  simpa using Finset.sum_congr (s₁:=I) rfl he

theorem Team.price_full (h : Team r W) : Best (r+2) (∑ i,W i) (r+1) := by
  apply (optimal h.compact).mpr
  let j : Tag r := 0
  refine ⟨shade j,shade_valid j,?_⟩
  change payoff (shade j) (∑ i,W i)=((r+1:ℕ):ℤ)
  rw [map_sum,← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have he : ∑ i∈Finset.univ.erase j, payoff (shade j) (W i)=
      ∑ _i∈Finset.univ.erase j,(1:ℤ) :=
    Finset.sum_congr rfl fun i hi =>
      (h.price_one i j).trans (ite_eq_right (Finset.mem_erase.mp hi).1)
  rw [he,h.price_one]
  simp [Tag]

end Helly
end
end KSFinal
