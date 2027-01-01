import DegreeLiftDetector

namespace DegreeLift

def alpha : Word := tuple 12 [1,8,9,6]

private theorem checkUnits : ∀ r : Fin 12, r.val.gcd 12 = 1 →
    2 * ([1,8,9,6].map (fun a => r.val * a % 12)).sum = 4*12 := by decide

theorem alpha_balanced : Balanced 12 [1,8,9,6] := by
  refine ⟨by decide, by decide, by simp [Valid], ?_⟩
  intro t ht
  have hm : (t%12).gcd 12 = 1 := by
    rw [← Nat.gcd_rec]
    exact ht
  have h := checkUnits ⟨t%12, Nat.mod_lt t (by decide)⟩ hm
  simpa only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,Nat.mod_mul_mod] using h

theorem alpha_scaled (k : Nat) (hk : 0 < k) :
    alpha = tuple (k*12) [k*1,k*8,k*9,k*6] := by
  simp only [alpha,tuple,lift_letter _ _ _ hk]

theorem alpha_hodge (k : Nat) (hk : 0 < k) : HodgeAt (k*12) alpha := by
  constructor
  · rw [alpha_scaled k hk]
    apply tuple_in_level
    simp [Valid]
    omega
  · exact .gen ⟨12,_,alpha_balanced,rfl⟩

private theorem not_odd_hit {a : Nat} (ha : ¬2∣a) : ¬Marked 12 a := by
  rintro ⟨m,h⟩
  have hp : 2 ∣ 12 := by decide
  have hc : Nat.Coprime 2 3 := by decide
  exact ha ((hc.pow_right m).dvd_of_dvd_mul_left (Nat.dvd_trans hp h))

theorem alpha_odd : alpha.eval detector = 1 := by
  have h1 : ¬Marked 12 1 := not_odd_hit (by decide)
  have h8 : Marked 12 8 := ⟨1,by decide⟩
  have h9 : ¬Marked 12 9 := not_odd_hit (by decide)
  have h6 : ¬Marked 12 6 := mark_half (k:=6) (by decide)
  simp [alpha,tuple,miss h1,hit h8,miss h9,miss h6]

theorem alpha_exceptional (d : Nat) : ¬UsualAt d alpha := by
  intro h
  have hh := pass_usual_at h
  rw [Pass,alpha_odd] at hh
  contradiction

theorem alpha_any_exceptional : ¬UsualAny alpha := by
  intro h
  have hh := pass_usual_any h
  rw [Pass,alpha_odd] at hh
  contradiction

theorem alpha_three (k : Nat) (hk : 0 < k) :
    HasRep (k*12) (UsualAt (k*12)) alpha 3 := by
  have hd : k*12 = 2*(k*6) := by omega
  have hm : LinearAt (k*12) (letter (k*12) (k*6)) := by
    constructor
    · refine ⟨[k*6],[],?_,by simp [Valid],?_⟩
      · simp [Valid]
        omega
      · exact eval_ext (by intro f; simp [tuple])
    · rw [hd]
      exact .gen (.half (by omega))
  refine ⟨[k*1,k*8,k*9],[],?_,by simp [Valid],?_,rfl⟩
  · simp [Valid]
    omega
  · refine ⟨_,0,hm,Span.zero,?_⟩
    rw [alpha_scaled k hk]
    apply eval_ext
    intro f
    simp only [tuple,eval_add,eval_sub,eval_zero]
    omega

theorem alpha_le_three (k : Nat) (hk : 0 < k) :
    levelLength (k*12) alpha ≤ 3 :=
  (minimum_spec ⟨_,alpha_three k hk⟩).2 3 (alpha_three k hk)

theorem usual_at_any {d : Nat} {x : Word} (h : UsualAt d x) : UsualAny x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  refine ⟨a,b,ha.2,?_,rfl⟩
  induction hb with
  | gen h => exact .gen ⟨d,h⟩
  | zero => exact .zero
  | add _ _ ha hb => exact .add ha hb
  | neg _ ha => exact .neg ha

theorem alpha_lift_three : HasRep 12 UsualAny alpha 3 := by
  obtain ⟨a,b,h₁,h₂,h₃,h₄⟩ := alpha_three 1 (by decide)
  exact ⟨a,b,h₁,h₂,usual_at_any h₃,h₄⟩

theorem alpha_lift_le_three : liftedLength alpha ≤ 3 := by
  have h : ∃ d, 1 < d ∧ HasRep d UsualAny alpha 3 := ⟨12,by decide,alpha_lift_three⟩
  exact (minimum_spec (P := fun n => ∃ d, 1 < d ∧ HasRep d UsualAny alpha n)
    ⟨3,h⟩).2 3 h

theorem witness_family (k : Nat) (hk : 0 < k) :
    HodgeAt (k*12) alpha ∧ ¬UsualAt (k*12) alpha ∧ levelLength (k*12) alpha ≤ 3 :=
  ⟨alpha_hodge k hk, alpha_exceptional _, alpha_le_three k hk⟩

theorem lower_bound_on_twelve {f : Nat → Nat} (h : LowerBound f)
    (k : Nat) (hk : 0 < k) : f (k*12) ≤ 3 := by
  obtain ⟨a,b,c⟩ := witness_family k hk
  exact Nat.le_trans (h _ (by omega) _ a b) c

theorem unbounded_exceptional (n : Nat) :
    ∃ d, n < d ∧ 12 ∣ d ∧ HodgeAt d alpha ∧
       ¬UsualAt d alpha ∧ levelLength d alpha ≤ 3 :=
  ⟨(n+1)*12,by omega,Nat.dvd_mul_left _ _,witness_family (n+1) (by omega)⟩

private theorem mem_le {x : Nat} {l : List Nat} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.mem_cons] at hx
    rw [List.sum_cons]
    rcases hx with h|h
    · omega
    · have := ih h
      omega

theorem no_finite_fibres {f : Nat → Nat} (h : LowerBound f) : ¬FiniteFibres f := by
  intro hf
  obtain ⟨s₀,h₀⟩ := hf 0
  obtain ⟨s₁,h₁⟩ := hf 1
  obtain ⟨s₂,h₂⟩ := hf 2
  obtain ⟨s₃,h₃⟩ := hf 3
  let k := s₀.sum + s₁.sum + s₂.sum + s₃.sum + 1
  have hk : 0 < k := by unfold k; omega
  have hv := lower_bound_on_twelve h k hk
  have hle : k*12 ≤ s₀.sum + s₁.sum + s₂.sum + s₃.sum := by
    rcases (show f (k*12) = 0 ∨ f (k*12) = 1 ∨ f (k*12) = 2 ∨
        f (k*12) = 3 by omega) with he|he|he|he
    · have := mem_le ((h₀ _).mp he)
      omega
    · have := mem_le ((h₁ _).mp he)
      omega
    · have := mem_le ((h₂ _).mp he)
      omega
    · have := mem_le ((h₃ _).mp he)
      omega
  unfold k at hle
  omega

theorem not_conjecture41 : ¬Conjecture41 := by
  rintro ⟨_,_,hf,h⟩
  exact no_finite_fibres h hf

end DegreeLift
