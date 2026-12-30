import KSFinalSfChain

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

theorem tile_sum (r : ℕ) : ∑ i, tile r i = ∑ j, twin r j := by
  let e := fun j : Fin (r+1) => rod r (2*j.val)
  let o := fun j : Fin (r+1) => rod r (2*j.val+1)
  have he (j : Fin r) : tile r j.castSucc.succ = o j.castSucc+e j.succ := by
    have hj := j.isLt
    change (if j.val+1=0 then _ else if j.val+1=r+1 then _ else
      rod r (2*(j.val+1)-1)+rod r (2*(j.val+1))) = _
    rw [ite_eq_right (by omega),ite_eq_right (by omega),
      show 2*(j.val+1)-1=2*j.val+1 by omega]
    rfl
  have h0 : tile r 0=e 0 := by simp [tile,e]
  have h1 : tile r (Fin.last r).succ=o (Fin.last r) := by simp [tile,o]
  have ht : (∑ j, twin r j)=(∑ j,e j)+(∑ j,o j) := by
    rw [← Finset.sum_add_distrib];rfl
  rw [ht,Fin.sum_univ_succ (tile r),h0,Fin.sum_univ_castSucc (fun j => tile r j.succ),
    h1,Fin.sum_univ_succ e,Fin.sum_univ_castSucc o]
  simp only [he,Finset.sum_add_distrib]
  ac_rfl

variable {r : ℕ} {W : Tag r → Word}

theorem Family.one (h : Family r W) (i : Tag r) : Build (depth r) (W i) 1 := (h i).2.1

theorem Family.compact (h : Family r W) :
    Build (depth r) (∑ i, W i) (r+1) := by
  choose V hV using twin_exists r
  have hw := Build.batch_one h.one
  have hv := Build.batch_one (fun i => (hV i).2.1)
  refine same_signal hw.live_all hw.makes hv ?_
  change mapSignal (depth r) (∑ j,V j)=mapSignal (depth r) (∑ i,W i)
  rw [map_sum,map_sum]
  have h1 (j) : mapSignal (depth r) (V j)=twin r j := (hV j).2.2
  have h2 (i) : mapSignal (depth r) (W i)=tile r i := (h i).2.2
  simp only [h1,h2,tile_sum]

def packet (W : Tag r → Word) (n : Tag r→ℕ) := ∑ i,n i • W i

theorem Family.direct (h : Family r W) (n : Tag r→ℕ) :
    Build (depth r) (packet W n) (∑ i, n i) := Build.repeat_one h.one n

theorem Family.upper (h : Family r W) (n : Tag r→ℕ) {p : ℕ} (hp : ∀ i,p≤n i) :
    Build (depth r) (packet W n) ((∑ i, n i)-p) := by
  let m := fun i => n i-p
  have he (i) : n i=m i+p := (Nat.sub_add_cancel (hp i)).symm
  have hw : packet W n=packet W m+p • (∑ i, W i) := by
    rw [packet,packet,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [he i,add_smul]
  have hc : (∑ i, n i)-p=(∑ i, m i)+p*(r+1) := by
    have hh : (∑ i,n i)=∑ i,(m i+p) := Finset.sum_congr rfl fun i _ => he i
    rw [hh,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,Nat.mul_comm (r+2) p,Nat.mul_succ p (r+1)]
    omega
  rw [hw,hc]
  exact (h.direct m).add (h.compact.nsmul p)

end Surface
end
end KSFinal
