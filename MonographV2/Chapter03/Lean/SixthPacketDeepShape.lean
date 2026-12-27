import SixthPacketDeepData
import SixthPacketGeneric
import SixthPacketBranches
import Mathlib.Data.Fin.VecNotation

namespace MF25.ReflectionSixthPacket.RatJet.Sixth.Deep
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
variable {A : Type} [CommRing A] [Algebra ℚ A]

def back0 : Factors := [(delta 1 value1,[(0,1)])]
theorem resolve0 (x : ℕ → A) (h1 : evalR 42 x (delta 1 value1)=0) :
    evalR 42 x (delta 0 stage0)=0 ↔ evalR 42 x (delta 0 value0)=0 := by
  have eq := reduction x stage0 value0 back0 (by decide +kernel) ⟨h1,True.intro⟩
  rw [delta_eval 0 (by decide),delta_eval 0 (by decide),eq]

def back6 : Factors := [(delta 0 value0,[(0,1/6)]), (delta 1 value1,[(0,-5/18)])]
theorem resolve6 (x : ℕ → A) (h0 : evalR 42 x (delta 0 value0)=0) (h1 : evalR 42 x (delta 1 value1)=0) :
    evalR 42 x (delta 6 stage6)=0 ↔ evalR 42 x (delta 6 value6)=0 := by
  have eq := reduction x stage6 value6 back6 (by decide +kernel) ⟨h0,h1,True.intro⟩
  rw [delta_eval 6 (by decide),delta_eval 6 (by decide),eq]

def back9 : Factors := [(delta 3 value3,[(0,-3/5)])]
theorem resolve9 (x : ℕ → A) (h3 : evalR 42 x (delta 3 value3)=0) :
    evalR 42 x (delta 9 stage9)=0 ↔ evalR 42 x (delta 9 value9)=0 := by
  have eq := reduction x stage9 value9 back9 (by decide +kernel) ⟨h3,True.intro⟩
  rw [delta_eval 9 (by decide),delta_eval 9 (by decide),eq]

def back2 : Factors := [(delta 3 value3,[(0,-1)])]
theorem resolve2 (x : ℕ → A) (h3 : evalR 42 x (delta 3 value3)=0) :
    evalR 42 x (delta 2 stage2)=0 ↔ evalR 42 x (delta 2 value2)=0 := by
  have eq := reduction x stage2 value2 back2 (by decide +kernel) ⟨h3,True.intro⟩
  rw [delta_eval 2 (by decide),delta_eval 2 (by decide),eq]

end
end MF25.ReflectionSixthPacket.RatJet.Sixth.Deep

namespace MF25.ReflectionSixthPacket.RatJet.Sixth.Deep
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
variable {A : Type} [CommRing A] [Algebra ℚ A]

theorem all_pivots (x : ℕ → A) :
    (evalR 42 x row0=0 ∧
      evalR 42 x row1=0 ∧
      evalR 42 x row2=0 ∧
      evalR 42 x row3=0 ∧
      evalR 42 x row4=0 ∧
      evalR 42 x row5=0 ∧
      evalR 42 x row6=0 ∧
      evalR 42 x row7=0 ∧
      evalR 42 x row8=0 ∧
      evalR 42 x row9=0 ∧
      evalR 42 x row10=0) ↔
    (evalR 42 x (delta 7 value7)=0 ∧
      evalR 42 x (delta 2 value2)=0 ∧
      evalR 42 x (delta 9 value9)=0 ∧
      evalR 42 x (delta 3 value3)=0 ∧
      evalR 42 x (delta 8 value8)=0 ∧
      evalR 42 x (delta 4 value4)=0 ∧
      evalR 42 x (delta 6 value6)=0 ∧
      evalR 42 x (delta 0 value0)=0 ∧
      evalR 42 x (delta 1 value1)=0 ∧
      evalR 42 x last1=0 ∧
      evalR 42 x last3=0) := by
  constructor
  · rintro ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10⟩
    have h7 := (reduce0 x).mp r0
    have h2 := (reduce5 x).mp r5
    have h9 := (reduce6 x h2).mp r6
    have h3 := (reduce10 x h9).mp r10
    have h8 := (reduce7 x h2 h3).mp r7
    have h4 := (reduce8 x h2 h3).mp r8
    have h6 := (reduce4 x h7 h2 h9 h3 h4).mp r4
    have h0 := (reduce2 x).mp r2
    have h1 := (reduce9 x h7 h2 h9 h3 h8 h4 h6).mp r9
    have z1 := (reduce1 x h7 h0 h1).mp r1
    have z3 := (reduce3 x h7 h0 h1).mp r3
    have v1 : evalR 42 x (delta 1 value1)=0 := h1
    have v0 : evalR 42 x (delta 0 value0)=0 := (resolve0 x v1).mp h0
    have v6 : evalR 42 x (delta 6 value6)=0 := (resolve6 x v0 v1).mp h6
    have v4 : evalR 42 x (delta 4 value4)=0 := h4
    have v8 : evalR 42 x (delta 8 value8)=0 := h8
    have v3 : evalR 42 x (delta 3 value3)=0 := h3
    have v9 : evalR 42 x (delta 9 value9)=0 := (resolve9 x v3).mp h9
    have v2 : evalR 42 x (delta 2 value2)=0 := (resolve2 x v3).mp h2
    have v7 : evalR 42 x (delta 7 value7)=0 := h7
    exact ⟨v7,v2,v9,v3,v8,v4,v6,v0,v1,z1,z3⟩
  · rintro ⟨v7,v2,v9,v3,v8,v4,v6,v0,v1,z1,z3⟩
    have h1 : evalR 42 x (delta 1 stage1)=0 := v1
    have h0 : evalR 42 x (delta 0 stage0)=0 := (resolve0 x v1).mpr v0
    have h6 : evalR 42 x (delta 6 stage6)=0 := (resolve6 x v0 v1).mpr v6
    have h4 : evalR 42 x (delta 4 stage4)=0 := v4
    have h8 : evalR 42 x (delta 8 stage8)=0 := v8
    have h3 : evalR 42 x (delta 3 stage3)=0 := v3
    have h9 : evalR 42 x (delta 9 stage9)=0 := (resolve9 x v3).mpr v9
    have h2 : evalR 42 x (delta 2 stage2)=0 := (resolve2 x v3).mpr v2
    have h7 : evalR 42 x (delta 7 stage7)=0 := v7
    have r0 := (reduce0 x).mpr h7
    have r5 := (reduce5 x).mpr h2
    have r6 := (reduce6 x h2).mpr h9
    have r10 := (reduce10 x h9).mpr h3
    have r7 := (reduce7 x h2 h3).mpr h8
    have r8 := (reduce8 x h2 h3).mpr h4
    have r4 := (reduce4 x h7 h2 h9 h3 h4).mpr h6
    have r2 := (reduce2 x).mpr h0
    have r9 := (reduce9 x h7 h2 h9 h3 h8 h4 h6).mpr h1
    have r1 := (reduce1 x h7 h0 h1).mpr z1
    have r3 := (reduce3 x h7 h0 h1).mpr z3
    exact ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10⟩
#print axioms all_pivots
end
end MF25.ReflectionSixthPacket.RatJet.Sixth.Deep

namespace MF25.ReflectionSixthPacket.RatJet.Sixth.Deep
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def vForm : Form :=
  (.add (.add (.scale (2805/65536) (.mul (.mul (.mul (.input 10) (.input 10)) (.input 10)) (.input 10)))
        (.scale (-187/1024) (.mul (.mul (.input 10) (.input 10)) (.input 12))))
        (.add (.scale (1/10) (.mul (.input 12) (.input 12)))
        (.add (.scale (13/64) (.mul (.input 10) (.input 15)))
        (.scale (-1/4) (.input 16)))))

def lForm : Form := .add (.scale (8/24) (.input 11)) (.scale (-7/24) (.input 10))
def ee : Form := .mul (.input 5) (.input 5)
def ew : Form := .mul (.input 5) (.input 13)
def ww : Form := .mul (.input 13) (.input 13)
def lw : Form := .mul lForm (.input 13)

def fA : Form := .add (.scale (2/3) (.input 5)) (.scale (-7/5) vForm)
def fP : Form :=
  .add (.add (.scale 40 (.mul fA fA)) (.scale (-4/3) ee)) lw
def fQ : Form :=
  .add (.add (.add (.scale 88 (.mul fA fA)) (.scale (-128/3) (.mul fA (.input 5))))
    (.scale (14/3) ee)) (.scale (-1) lw)

variable {E : Type} [Field E] [CharZero E]

theorem solved_value (x : ℕ → E) : evalR 42 x value4 = vForm.eval x :=
  Form.literal x vForm value4 (by decide +kernel)

theorem test_value : vForm.eval (fill 0 0 testLabel) = -1/4 := by decide +kernel

theorem value_generic (x : ℕ → E) (hx : AlgebraicIndependent ℚ (x ∘ pos)) :
    evalR 42 x value4 ≠ 0 := by
  have h := label_nonzero 0 0 vForm (by rw [test_value];norm_num) x hx
  rw [solved_value]
  have eq : vForm.eval x = vForm.eval (fill 0 0 (x ∘ pos)) := by
    simp only [vForm,Form.eval]
    rfl
  rw [eq]
  exact h

theorem deep_a (x : ℕ → E) : evalR 42 x value0 = a (x 5) (evalR 42 x value4) := by
  rw [Form.literal x fA value0 (by decide +kernel),solved_value]
  norm_num [fA,Form.eval,a]; ring

theorem lastP (x : ℕ → E) : evalR 42 x last1 = P' (a (x 5) (evalR 42 x value4)) (x 5) (x 13) (ell x) := by
  rw [Form.literal x fP last1 (by decide +kernel),solved_value]
  norm_num [fP,Form.eval,lw,lForm,ell,ee,a,fA,P']; ring

theorem lastQ (x : ℕ → E) : evalR 42 x last3 = Q' (a (x 5) (evalR 42 x value4)) (x 5) (x 13) (ell x) := by
  rw [Form.literal x fQ last3 (by decide +kernel),solved_value]
  norm_num [fQ,Form.eval,lw,lForm,ell,ee,a,fA,Q']; ring


theorem transverse (x : ℕ → E) (hx : AlgebraicIndependent ℚ (x ∘ pos))
    (hp : evalR 42 x last1=0) (hq : evalR 42 x last3=0) :
    x 5≠0 ∧ x 13≠0 ∧ evalR 42 x value4≠0 ∧
    secondJac (x 5) (evalR 42 x value4) (ell x) ≠ 0 := by
  rw [lastP] at hp
  rw [lastQ] at hq
  have hv := value_generic x hx
  obtain ⟨he,hw⟩ := second_split hp hq hv
  exact ⟨he,hw,hv,second_simple hp hq (ell_ne x hx) hv⟩

#print axioms solved_value
#print axioms test_value
#print axioms value_generic
#print axioms lastP
#print axioms lastQ
#print axioms transverse
end
end MF25.ReflectionSixthPacket.RatJet.Sixth.Deep

namespace MF25.ReflectionSixthPacket.RatJet.Sixth.Deep
open Solution
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 23000

def table : Solution.Data where
  row := ![row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10]
  value := ![value0, value1, value2, value3, value4, [], value6, value7, value8, value9]
  p := last1
  q := last3
  hp := by decide +kernel
  hq := by decide +kernel
  hv := by decide +kernel

theorem table_valid (A : Type) [CommRing A] [Algebra ℚ A] : table.valid A := by
  intro x
  have h := all_pivots x
  rw [delta_eval 7 (by decide),delta_eval 2 (by decide),delta_eval 9 (by decide),delta_eval 3 (by decide),delta_eval 8 (by decide),delta_eval 4 (by decide),delta_eval 6 (by decide),delta_eval 0 (by decide),delta_eval 1 (by decide)] at h
  simp only [sub_eq_zero] at h
  constructor
  · intro hr
    obtain ⟨v7,v2,v9,v3,v8,v4,v6,v0,v1,hp,hq⟩ := h.mp ⟨hr 0,hr 1,hr 2,hr 3,hr 4,hr 5,hr 6,hr 7,hr 8,hr 9,hr 10⟩
    refine ⟨?_,hp,hq⟩
    intro j hj
    fin_cases j
    · exact v0
    · exact v1
    · exact v2
    · exact v3
    · exact v4
    · exact (hj rfl).elim
    · exact v6
    · exact v7
    · exact v8
    · exact v9
  · rintro ⟨hv,hp,hq⟩
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h.mpr ⟨hv 7 (by decide),hv 2 (by decide),hv 9 (by decide),hv 3 (by decide),hv 8 (by decide),hv 4 (by decide),hv 6 (by decide),hv 0 (by decide),hv 1 (by decide),hp,hq⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10

/-- Includes nonreduced coefficient algebras. -/
def two_coordinates {A : Type} [CommRing A] [Algebra ℚ A] (x : ℕ → A) :
    table.Solutions x ≃ table.Pairs x := table.eliminate x (table_valid A)

#print axioms table_valid
#print axioms two_coordinates
end
end MF25.ReflectionSixthPacket.RatJet.Sixth.Deep
