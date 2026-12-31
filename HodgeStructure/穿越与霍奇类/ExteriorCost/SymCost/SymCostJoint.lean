import SymCostCMSize

namespace SymCost

open Finset

variable {n d r D k : ℕ} {P : Finset (Fin n)}

def netCost (w : Use n d r D P) : ℕ :=
  (∑ i, (w.x i).natAbs) + (∑ i, ∑ j, (w.y i j).natAbs)/2 + w.z.natAbs

def grade (d r : ℕ) : ℕ := (d+1)*r+d*(r%2)

theorem count_level (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1)
    (hN : w.N=0) : ∃ v : ℤ, netCost w =
      (d+1) * ((v+r).natAbs + v.natAbs) + w.z.natAbs ∧
      w.z=(d:ℤ)*(2*v+r) ∧ - (w.M:ℤ) ≤ v ∧ v+r ≤ w.M := by
  obtain ⟨v,hz,h₁,h₂⟩ := no_double w hp hn hN
  have hy (i j : Fin n) : w.y i j = 0 := by
    have h := w.ylim i j
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<#P by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<#Pᶜ by omega)
  refine ⟨v,?_,hz,(h₂ j hj) ▸ (w.xlim j).1,(h₁ i hi) ▸ (w.xlim i).2⟩
  unfold netCost
  rw [← sum_add_sum_compl P,sum_congr rfl (fun i hi => congrArg Int.natAbs (h₁ i hi)),
    sum_congr (s₁:=Pᶜ) rfl (fun i hi => congrArg Int.natAbs (h₂ i hi))]
  simp [hy,hp,hn,Nat.mul_add]

theorem rigid_multiplicity (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1)
    (h : D ≤ sizeCost d r) : w.N=0 ∧ w.M=(r+1)/2 ∧ w.T=d*(r%2) := by
  have hN := optimum_has_no_double w hp hn h
  have hM := ledger_width (ledger w hp hn)
  have hT := spare_cost (ledger w hp hn)
  change (r+1)/2 ≤ w.M+d*w.N at hM
  change d*(r%2) ≤ (d+1)*w.N+w.T at hT
  rw [hN,mul_zero,add_zero] at hM
  rw [hN,mul_zero,zero_add] at hT
  have hs := w.size.trans h
  rw [hN,mul_zero,add_zero,sizeCost] at hs
  have he : w.M = (r+1)/2 :=
    le_antisymm (Nat.le_of_mul_le_mul_left (by omega) (show 0 < 2*(d+1) by omega)) hM
  rw [he] at hs
  exact ⟨hN,he,by omega⟩

theorem rigid_grade (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1)
    (h : D ≤ sizeCost d r) : netCost w = grade d r := by
  obtain ⟨hN,hM,hT⟩ := rigid_multiplicity w hp hn h
  obtain ⟨v,he,hz,hl,hh⟩ := count_level w hp hn hN
  have hv : (v+r).natAbs+v.natAbs = r := by omega
  have hZ := signed_parity d w.z.natAbs r v
    (by rw [← hz];omega) (by rw [← hz];omega)
  have hZ' : w.z.natAbs=d*(r%2) := by have := w.zlim;omega
  rw [he,hv,hZ',grade]

def Joint (d r D k : ℕ) (P : Finset (Fin n)) : Prop :=
   ∃ w : Use n d r D P, netCost w ≤ k

theorem joint_minimum (hp : #P=d+1) (hn : #Pᶜ=d+1) (h : D ≤ sizeCost d r) :
    Joint d r D k P ↔ sizeCost d r ≤ D ∧ grade d r ≤ k := by
  constructor
  · rintro ⟨w,hw⟩
    rw [rigid_grade w hp hn h] at hw
    exact ⟨width_min w hp hn,hw⟩
  · rintro ⟨hs,hk⟩
    refine ⟨exact_use hp hn hs,?_⟩
    rwa [rigid_grade _ hp hn h]

end SymCost
