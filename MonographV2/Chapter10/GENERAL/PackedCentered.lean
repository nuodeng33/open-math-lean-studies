import CenteredSmooth
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

def packedData (m:ℕ) (x:FreeIndex m→ℝ) : CenteredData where
  a := slots m (fillFree m x) 2 1
  b := slots m (fillFree m x) 3 1
  lambda := slots m (fillFree m x) (2*m) (m+1)
  c := fun r=>slots m (fillFree m x) r 0
  u := fun j i=>slots m (fillFree m x) (2*(j-1)) (i+1)
  d := fun j i=>slots m (fillFree m x) (2*(j-1)+1) (i+1)
  read := slots m (fillFree m x) (2*m)
  pad := slots m (fillFree m x)

def packedRows (p:CenteredData) (m r i:ℕ) : ℝ :=
  if r<2*m then
    if i=0 then p.c r
    else if i=r/2+1 then 1
    else if i<r/2+1 then
      if r=2 then p.a else if r=3 then p.b
      else if r%2=0 then p.u (r/2+1) (i-1) else p.d (r/2+1) (i-1)
    else p.pad r i
  else if i=m+1 then p.lambda else p.read i

def packCentered (m:ℕ) (p:CenteredData) : FreeIndex m→ℝ :=
  fun k=>encode m (packedRows p m) k.val

lemma fillFree_packCentered (m:ℕ) (p:CenteredData) :
    fillFree m (packCentered m p)=encode m (packedRows p m) := by
  funext k
  unfold fillFree
  split
  · rename_i h
    unfold isPivot at h
    unfold encode
    rw [packedRows,ite_eq_left h.1,ite_eq_right (by rw [h.2]; exact Nat.succ_ne_zero _),ite_eq_left h.2]
  · rfl

lemma packedData_slot (m:ℕ) (p:CenteredData) {r i:ℕ} (hr:r<2*m+1) (hi:i<m+2) :
    slots m (fillFree m (packCentered m p)) r i=packedRows p m r i := by
  rw [fillFree_packCentered,slots_encode _ _ hr hi]

structure CenteredAgree (m:ℕ) (p q:CenteredData) : Prop where
  ha : p.a=q.a
  hb : p.b=q.b
  hlam : p.lambda=q.lambda
  hc : ∀ r<2*m,p.c r=q.c r
  hu : ∀ j,3≤j → j≤m → ∀ i<j-1,p.u j i=q.u j i
  hd : ∀ j,3≤j → j≤m → ∀ i<j-1,p.d j i=q.d j i
  hr : ∀ i≤m,p.read i=q.read i
  hp : ∀ (r i : ℕ), (r < 2*m) → (i < m+2) → (r/2+1 < i) → p.pad r i=q.pad r i

theorem packedData_pack_agree {m:ℕ} (hm:2≤m) (p:CenteredData) :
    CenteredAgree m (packedData m (packCentered m p)) p := by
  constructor
  · change slots m (fillFree m (packCentered m p)) 2 1=p.a
    rw [packedData_slot m p (by omega) (by omega)]
    simp [packedRows,show 2<2*m by omega]
  · change slots m (fillFree m (packCentered m p)) 3 1=p.b
    rw [packedData_slot m p (by omega) (by omega)]
    simp [packedRows,show 3<2*m by omega]
  · change slots m (fillFree m (packCentered m p)) (2*m) (m+1)=p.lambda
    rw [packedData_slot m p (by omega) (by omega)]
    simp [packedRows]
  · intro r hr
    change slots m (fillFree m (packCentered m p)) r 0=p.c r
    rw [packedData_slot m p (by omega) (by omega)]
    simp [packedRows,hr]
  · intro j hj hjm i hi
    change slots m (fillFree m (packCentered m p)) (2*(j-1)) (i+1)=p.u j i
    rw [packedData_slot m p (by omega) (by omega)]
    simp [packedRows,show 2*(j-1)<2*m by omega,show 2*(j-1)/2=j-1 by omega,
      show i+1≠j by omega,show i+1<j by omega,show 2*(j-1)≠2 by omega,
      show 2*(j-1)≠3 by omega,show j-1+1=j by omega]
  · intro j hj hjm i hi
    change slots m (fillFree m (packCentered m p)) (2*(j-1)+1) (i+1)=p.d j i
    rw [packedData_slot m p (by omega) (by omega)]
    simp [packedRows,show 2*(j-1)+1<2*m by omega,show (2*(j-1)+1)/2=j-1 by omega,
      show i+1≠j by omega,show i+1<j by omega,show 2*(j-1)+1≠2 by omega,
      show 2*(j-1)+1≠3 by omega,show j-1+1=j by omega]
  · intro i hi
    change slots m (fillFree m (packCentered m p)) (2*m) i=p.read i
    rw [packedData_slot m p (by omega) (by omega)]
    simp [packedRows,show i≠m+1 by omega]
  · intro r i hr hi h
    change slots m (fillFree m (packCentered m p)) r i=p.pad r i
    rw [packedData_slot m p (by omega) hi]
    simp [packedRows,hr,show i≠0 by omega,show i≠r/2+1 by omega,show ¬i<r/2+1 by omega]

lemma packedData_smooth (m:ℕ) : CenteredSmooth (packedData m) := by
  have hs : ∀ r i,ContDiff ℝ 1 (fun x : FreeIndex m→ℝ=>slots m (fillFree m x) r i) := by
    intro r i
    unfold slots
    split
    · unfold fillFree
      split
      · exact contDiff_const
      · rename_i hslot hfree
        exact contDiff_apply ℝ (fun _ : FreeIndex m=>ℝ) ⟨⟨(m+2)*r+i,hslot⟩,hfree⟩
    · exact contDiff_const
  exact ⟨hs _ _,hs _ _,hs _ _,fun _=>hs _ _,fun _ _=>hs _ _,fun _ _=>hs _ _,fun _=>hs _ _,hs⟩

end
end MF01.General
