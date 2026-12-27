module

public import RankCompetition.NR01.GaleTenLPGrid
public import RankCompetition.NR01.GaleTenSmall39
public import RankCompetition.NR01.CapInterior

/-!
# Interpretation of the rectangles on the last two hidden indices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples

open Nine (code)
open Forty.Check (hit_or code_face face)
set_option maxHeartbeats 1200000

variable {v x i j k a e p w : ℕ} {ns : List ℕ} {X Y Z : Face}

private theorem spaced (x : ℕ) : Spaced 44 (slant x) := by
  intro i hi hp j h
  exact hp.ne' ((repeat_single (by decide : 0 < 44) hi _ j).mp (hit_both.mp h).2).2

private theorem at_start (x : ℕ) (hj : j < 42) : hit (j*44) (slant x) ↔ hit j x := by
  rw [slant,hit_both]
  have h0 : hit (j*44) (repeatOne 44 42) := by
    have h := (repeat_single (by decide : 0 < 44) (by decide : 0 < 44)
      42 j).mpr ⟨hj,rfl⟩
    simpa only [Nat.zero_add] using h
  have hx : x % (2^42) < 2^43 :=
    (Nat.mod_lt _ (Nat.two_pow_pos 42)).trans (by decide)
  rw [and_iff_left h0,show j*44 = j+j*43 by omega,repeats hx (show j < 43 by omega),
    and_iff_right hj,hit,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
  rfl

theorem in_box (hi : i < 42) (hj : j < 42) :
    hit (i+j*44) (box v x) ↔ hit i v ∧ hit j x := by
  have ht : i < 44 := by omega
  rw [box,(spaced x).product (Nat.mod_lt _ (Nat.two_pow_pos _)) ht j,at_start _ hj]
  simp only [hit,Nat.testBit_mod_two_pow,decide_eq_true ht,Bool.true_and,and_comm]

theorem avoided (hj : j < 42) (hk : k < 42) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    hit (j+k*44) (avoid i) := by
  have ho (a : ℕ) (ha : a < 42) (he : i ≠ a) : hit a (minus rail42 (1 <<< i)) := by
    have hu : hit a rail42 := by
      change hit a (2^42-1)
      rw [hit,Nat.testBit_two_pow_sub_one,decide_eq_true ha]
    rw [hit_minus hu,hit,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_false he]
    decide
  have h₀ := (in_box hj hk).mpr ⟨ho j hj hij,ho k hk hik⟩
  rw [avoid,hit_minus h₀]
  intro h
  let l := j+k*44
  have hz : hit (l%45 + (l/45)*45) (repeatOne 45 42) := by
    rw [mul_comm (l/45),Nat.mod_add_div]
    exact h
  have hv := ((repeat_single (by decide : 0 < 45) (Nat.mod_lt _ (by decide)) _ _).mp hz).2
  unfold l at hv
  omega

theorem gate_far (hx : ns[i]? = some x) :
    hit i (gate ns e).far ↔ points e x = 0 := by
  rw [gate,mark_at hx,beq_iff_eq]

theorem gate_out (hx : ns[i]? = some x) :
    hit i (gate ns e).outside ↔ points e x < required e := by
  rw [gate,mark_at hx,decide_eq_true_eq]

theorem unshaded {y z : ℕ} (hj : j < 42) (hk : k < 42)
    (hx : ns[i]? = some x) (hy : ns[j]? = some y) (hz : ns[k]? = some z)
    (h : required e ≤ points e x + points e y + points e z) :
    ¬ hit (j+k*44) (shade (gate ns e) i) := by
  rw [shade]
  split
  · rename_i ha
    have h₁ := (gate_far hx).mp ha
    change ¬ hit _ (box (gate ns e).far (gate ns e).outside |||
      box (gate ns e).outside (gate ns e).far)
    rw [hit_or,in_box hj hk,in_box hj hk,gate_far hy,gate_far hz,gate_out hy,gate_out hz]
    omega
  split
  · rename_i ha
    have h₁ := (gate_out hx).mp ha
    change ¬ hit _ (box (gate ns e).far (gate ns e).far)
    rw [in_box hj hk,gate_far hy,gate_far hz]
    omega
  exact unhit_zero

private theorem ticket_face {b c : ℕ} (ha : a < 1024) (hb : b < 1024) (hc : c < 1024)
    {r s t : ℕ} (ea : nameAt ns r = a) (eb : nameAt ns s = b) (ec : nameAt ns t = c)
    (hx : ns[i]? = some (code X)) (h : hit i ((1 <<< r) ||| (1 <<< s) ||| (1 <<< t))) :
    X ∈ ({face a,face b,face c} : Family) := by
  simp only [hit,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow,decide_eq_true_eq] at h
  have ht : nameAt ns i = code X := by simp [nameAt,hx]
  rw [mem_insert,mem_insert,mem_singleton]
  rcases h with (h|h)|h
  · left
    exact Nine.code_inj (ht.symm.trans ((congrArg (nameAt ns) h.symm).trans
      (ea.trans (code_face ha).symm)))
  · right; left
    exact Nine.code_inj (ht.symm.trans ((congrArg (nameAt ns) h.symm).trans
      (eb.trans (code_face hb).symm)))
  right; right
  exact Nine.code_inj (ht.symm.trans ((congrArg (nameAt ns) h.symm).trans
    (ec.trans (code_face hc).symm)))

theorem no_ticket (hA : (maskSets p w).card = 42) (h : Rules39 (maskSets p w) {X,Y,Z})
    (hj : j < 42) (hk : k < 42)
    (hx : ns[i]? = some (code X)) (hy : ns[j]? = some (code Y)) (hz : ns[k]? = some (code Z))
    (v : ℕ) : ¬ hit (j+k*44) (known ns p w v i) := by
  simp only [known]
  split
  · rename_i eh
    rw [in_box hj hk]
    intro hg
    change hit i (ticket p w ns v) at eh
    simp only [ticket] at eh hg
    split at eh
    · rename_i ha
      rw [ite_eq_left ha] at hg
      let a := nameAt ns (v%64)
      let b := nameAt ns ((v >>> 6)%64)
      let c := nameAt ns (v >>> 12)
      have hv : ThirtyNine.Listed p w a b c := ha
      have he := hv
      simp only [ThirtyNine.Listed,Bool.and_eq_true,decide_eq_true_eq] at he
      have h₁ : a < 1024 := by omega
      have h₂ : b < 1024 := by omega
      have h₃ : c < 1024 := by omega
      have hsub : ({X,Y,Z} : Family) ⊆ {face a,face b,face c} :=
        insert_subset (ticket_face h₁ h₂ h₃ rfl rfl rfl hx eh)
          (insert_subset (ticket_face h₁ h₂ h₃ rfl rfl rfl hy hg.1)
            (singleton_subset_iff.mpr (ticket_face h₁ h₂ h₃ rfl rfl rfl hz hg.2)))
      have heq := eq_of_subset_of_card_le hsub (by
        have hsize := h.size
        have ht := card_insert_le (face a) ({face b,face c} : Family)
        have hs := card_insert_le (face b) ({face c} : Family)
        rw [card_singleton] at hs
        omega)
      rw [heq] at h
      apply ThirtyNine.small39 _ h
      rwa [code_face h₁,code_face h₂,code_face h₃]
    exact unhit_zero eh
  exact unhit_zero

end RankCompetition.NR01.Odd.Ten.Verify.Triples
