import WeaveLabels

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {B C : Type*} [Fintype B] {n : B → ℕ} {e : B → Finset C}
variable {d : UnitSlots n × Bool → ℤ} {f : UnitSlots n → C}

def Timetable (e : B → Finset C) (w : B → ℕ) (N : ℤ)
    (n : B → ℕ) (f : UnitSlots n → C) (d : UnitSlots n × Bool → ℤ) (D : ℤ) : Prop :=
  Represents e n f ∧ 0 < D ∧ (∀ i, 2 ≤ d i) ∧
    ∀ s : Set C, ∀ L : ℤ, L ≤ N*D →
      (CurveArises d (Within (tag f) s) (L+1) ↔
        ∃ b, ↑(e b) ⊆ s ∧ D*(w b:ℤ) ≤ L)

theorem labelled [DecidableEq B] {R K : ℤ} (he : ∀ b, 1 < (e b).card)
    (hf : Represents e n f)
    (ht : Timed (fun i : UnitSlots n => i.1) f K d R)
    (s : Set C) (L : ℤ) (hl : L ≤ K*R) :
    CurveArises d (Within (tag f) s) (L+1) ↔
      ∃ b, ↑(e b) ⊆ s ∧ R*(2*(n b:ℤ)) ≤ L := by
  rw [ht.2.2 s L hl]
  constructor
  · rintro ⟨⟨b,_⟩,h,hp⟩
    rw [slotCount] at hp
    exact ⟨b,(slotSet hf b s).mp h,hp⟩
  · rintro ⟨b,h,hp⟩
    obtain ⟨c,hc⟩ := card_pos.mp (lt_trans zero_lt_one (he b))
    obtain ⟨i,_⟩ := (hf b c).mp hc
    exact ⟨⟨b,i⟩,(slotSet hf b s).mpr h,by rw [slotCount]; exact hp⟩

theorem calendar {N : ℤ} (hN : 0 < N)
    (he : ∀ b, 1 < (e b).card) (w : B → ℕ) (hw : ∀ b, 0 < w b) :
    ∃ n f d D, Timetable e w N n f d D := by
  classical
  obtain ⟨A,hA⟩ := Finite.exists_le (fun b => (e b).card)
  let M := A+1
  have hM : 0 < M := by unfold M; omega
  let n (b : B) := M*w b
  have hn (b : B) : (e b).card ≤ n b :=
    (hA b).trans ((Nat.le_succ A).trans (Nat.le_mul_of_pos_right M (hw b)))
  obtain ⟨f,hf⟩ := represent he hn
  let K : ℤ := 2*(M:ℤ)*N
  have hm : 0 < (M:ℤ) := by exact_mod_cast hM
  have hk : 0 < K := mul_pos (mul_pos (by decide) hm) hN
  obtain ⟨d,R,ht⟩ := timeTable (fun i : UnitSlots n => i.1) f hk
  let D := 2*(M:ℤ)*R
  refine ⟨n,f,d,D,hf,mul_pos (mul_pos (by decide) hm) ht.1,ht.2.1,?_⟩
  intro s L hl
  have hx : L ≤ K*R := by rw [show K*R=N*D by unfold D K;ring];exact hl
  rw [labelled he hf ht s L hx]
  have hz (b : B) : R*(2*(n b:ℤ)) = D*(w b:ℤ) := by
    unfold n D
    rw [Nat.cast_mul]
    ring
  simp only [hz]

end
end FiniteHodge
