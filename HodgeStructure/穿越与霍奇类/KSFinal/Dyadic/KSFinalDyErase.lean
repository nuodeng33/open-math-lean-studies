import KSFinalDyTaylor

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

variable {m h d : ℕ} {s c : ℤ} {P : ℤ[X]}


/-- Translation to the existing Chord rays uses the full polynomial
    score, not only equality modulo the defining relation. -/
def forward (s : ℤ) (T : Row d) : Row d := fun i => taylor (s+1) (T i)

def back (s : ℤ) (T : Row d) : Row d := fun i => taylor (-(s+1)) (T i)

theorem forward_back (s : ℤ) (T : Row d) : forward s (back s T)=T := by
  ext i
  simp [forward,back,taylor_taylor]

theorem transfer (s : ℤ) (m : ℕ) (c : ℤ) (T : Row d) :
    taylor (s+1) (familyScore s m c T)=CycleRead.score m c (forward s T) := by
  have he : X+C (s+1)-C (center s m c)=X-C (centre m c) := by
    rw [center,centre,map_sub,map_sub,map_add,map_neg]
    ring
  simp only [familyScore,map_sum,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,he,
    forward,score,joint,ray,step]

theorem transport_zero (s : ℤ) {T : Row d} (ht : CycleRead.score m c T=0) :
    familyScore s m c (back s T)=0 := by
  rw [← taylor_eq_zero (s+1),transfer,forward_back,ht]

theorem erase_score_zero (i j : Fin (d+1)) (b u : ℤ[X])
    (he : ray m c i*b=ray m c j*u) :
    familyScore s m c (back s (CycleRead.erase i j b u))=0 := by
  apply transport_zero
  rw [erase_score,he,sub_self]

theorem erase_back (s : ℤ) (i j : Fin (d+1)) (h : i≠j) (b u : ℤ[X]) :
    back s (CycleRead.erase i j b u) (some i)=0 := by simp [back,CycleRead.erase,h]

/-- Three missing positions work for every admissible relation,
    including both signs and every common integer translation. -/
theorem vanish_split (s c : ℤ) (h1 : 0<d) {b : ℤ[X]} (hb : (m:ℤ)∣b.eval s) :
    ∃ (P Q : Row d) (i j : Fin (d+1)), familyScore s m c P=0 ∧
      familyScore s m c Q=0 ∧ P (some i)=0 ∧ Q (some j)=0 ∧ P none+Q none=b := by
  let b' := taylor (s+1) b
  have hb' : (m:ℤ)∣b'.eval (-1) := by
    rw [show b'=taylor (s+1) b from rfl,taylor_eval,show -1+(s+1)=s by ring]
    exact hb
  let i : Fin (d+1) := ⟨0,by omega⟩
  let j : Fin (d+1) := ⟨1,by omega⟩
  have hne : i≠j := fun e => by have := congrArg Fin.val e; change 0=1 at this;omega
  have ht := neighboring m c i j rfl
  obtain ⟨w,hw⟩ := (read_centre m b' c).mpr hb'
  obtain ⟨U,hU⟩ := (show step m c ∣ b' - C (b'.eval (centre m c)) from X_sub_C_dvd_sub_C_eval ..)
  refine ⟨back s (CycleRead.erase i j (step m c*U) (C (m:ℤ)*U)),
    back s (CycleRead.erase j i (C (m:ℤ)*C w) (step m c*C w)),i,j,
    erase_score_zero i j _ _ ?_,erase_score_zero j i _ _ ?_,
    erase_back s i j hne _ _,erase_back s j i hne.symm _ _,?_⟩
  · rw [←mul_assoc,mul_comm _ (step m c),ht];ring
  · rw [←mul_assoc,mul_comm _ (C (m:ℤ)),←ht];ring
  · rw [hw,map_mul] at hU
    change taylor (-(s+1)) (step m c*U) + taylor (-(s+1)) (C (m:ℤ)*C w)=b
    rw [← map_add,← hU,sub_add_cancel]
    simp [b',taylor_taylor]

end Dyadic
end
end KSFinal
