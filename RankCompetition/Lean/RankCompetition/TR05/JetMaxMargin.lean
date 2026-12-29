module

public import RankCompetition.TR05.JetMaxRoom

/-!
At the exact boundary, two coefficient rows are available for the initial entries.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.MaxAxis

variable {N h M r f s : ℕ}

theorem last_margin (hN : 5 ≤ N) (hh : 0 < h) (hr : N < r)
    (ha : r*(N+h) ≤ N*M) (he : r+(f+1)*(h-1) = M)
    (hw : Buffer N h M 1) (hs : 0 < s) (hs' : s ≤ N) (hb : r = s+f*N) :
    1 ≤ f ∧ f ≤ h-1 ∧ s+2 ≤ N := by
  have h₁ : 1 ≤ f := by
    by_contra! h
    rw [show f=0 by omega,zero_mul] at hb
    omega
  have h₂ : f ≤ h-1 := by
    by_contra! hg
    have he' : M ≤ r+f*h := by
      rw [← he,Nat.succ_mul]
      have hx : f*(h-1)+f=f*h := by rw [← Nat.mul_succ,show (h-1).succ=h by omega]
      omega
    have hs'' : f*N*h < r*h := Nat.mul_lt_mul_of_pos_right (by omega) hh
    nlinarith only [ha,hs'',Nat.mul_le_mul_left N he']
  refine ⟨h₁,h₂,?_⟩
  by_contra! hm
  have h₃ : N*(f+1) ≤ h := by
    have ht : r*h ≤ N*((f+1)*(h-1)) := by nlinarith only [ha,congrArg (fun w => N*w) he]
    have hf : N*(f+1) ≤ r+1 := by rw [Nat.mul_succ,Nat.mul_comm N f];omega
    have hu : N*(f+1)*(h-1) + N*(f+1) = N*(f+1)*h := by
      rw [← Nat.mul_succ,show (h-1).succ=h by omega]
    nlinarith only [ht,hu,Nat.mul_le_mul_right h hf]
  have hd : r ≤ N*(f+1) := by rw [Nat.mul_succ,Nat.mul_comm N f];omega
  have he' : M ≤ (f+1)*(N+h) := by
    nlinarith only [hd,he,Nat.mul_le_mul_left (f+1) (Nat.sub_le h 1)]
  unfold Buffer at hw
  simp only [Nat.sub_self,add_zero] at hw
  have hf : (N-1)*(f+1)<h := by
    have hk : (N-1)*(f+1)+(f+1)=N*(f+1) := by
      rw [← Nat.succ_mul,show (N-1).succ=N by omega]
    omega
  nlinarith only [hw,Nat.mul_lt_mul_of_pos_right hf (by omega : 0 < N+h),
    Nat.mul_le_mul_left (N-1) he']

end RankCompetition.TR05.Jet.MaxAxis
