import SixthPacketFirstData
import SixthPacketGeneric
import SixthPacketBranches
import Mathlib.Data.Fin.VecNotation

namespace MF25.ReflectionSixthPacket.RatJet.Sixth.First
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
variable {A : Type} [CommRing A] [Algebra ℚ A]

def factors8 : Factors := [(delta 6 stage6,[(3,43/6), (66,85/54), (129,-50/81), (4097,-5), (4160,5/3), (262145,-9/2), (262208,5/6), (1073741826,-85/81), (1073741889,200/243), (1073745920,-10/9), (1074003968,-5/9), (2147483649,-200/729), (68719476738,-13/3), (68719476801,20/9), (68719480832,-6), (68719738880,-3), (69793218561,-40/27), (137438953473,-8), (281474976710656,-2), (1152921504606846978,-27/4), (1152921504606847041,-5/3), (1152921504606847104,25/108), (1152921504606851072,2), (1152921504607109120,2), (1152921505680588801,10/9), (1152921505680588864,-25/81), (1152921506754330624,25/243), (1152921573326323713,11/2), (1152921573326323776,-5/6), (1152921574400065536,5/9), (1152921642045800448,3), (2305843009213693953,4/3), (2305843009213694016,5/9), (2305843010287435776,-10/27), (2305843077933170688,-2), (3458764513820540928,1/9), (4722366482869645213697,2), (4722366482869645213760,-5/9), (4722366482870718955520,10/27), (4722366482938364690432,2), (4723519404374252060672,-8/9), (302231454903657293676546,-17/27), (302231454903657293676609,40/81), (302231454903657293680640,-2/3), (302231454903657293938688,-1/3), (302231454903658367418369,-80/243), (302231454903726013153281,-8/9), (302232607825161900523521,2/3), (302232607825161900523584,-5/27), (302232607825162974265344,10/81), (302232607825230620000256,1/3), (302233760746666507370496,-2/9), (306953821386526938890240,2/9), (604462909807314587353089,-8/81), (604464062728819194200064,1/27), (1237940039285380274899124224,1/9)]), (delta 1 stage1,[(3,-140/81), (66,-175/324), (129,125/729), (4097,5/3), (4160,-25/54), (262145,25/18), (262208,-25/108), (1073741826,175/486), (1073741889,-500/2187), (1073745920,25/81), (1074003968,25/162), (2147483649,500/6561), (281474976710656,5/9), (1152921504606846978,115/72), (1152921504606847041,325/648), (1152921504606847104,-125/1944), (1152921504606851072,-5/9), (1152921504607109120,-5/9), (1152921505680588801,-325/972), (1152921505680588864,125/1458), (1152921506754330624,-125/4374), (2305843009213693953,-5/18), (2305843009213694016,-25/162), (2305843010287435776,25/243), (3458764513820540928,-5/162), (4722366482869645213697,-35/54), (4722366482869645213760,25/162), (4722366482870718955520,-25/243), (4723519404374252060672,20/81), (302231454903657293676546,35/162), (302231454903657293676609,-100/729), (302231454903657293680640,5/27), (302231454903657293938688,5/54), (302231454903658367418369,200/2187), (302232607825161900523521,-65/324), (302232607825161900523584,25/486), (302232607825162974265344,-25/729), (302233760746666507370496,5/81), (306953821386526938890240,-5/81), (604462909807314587353089,20/729), (604464062728819194200064,-5/486), (1237940039285380274899124224,-5/162)]), (delta 0 stage0,[(3,-785/324), (4097,115/54), (262145,335/108), (1073741826,-785/486), (1073745920,115/81), (1074003968,335/162), (2147483649,-785/729), (3221225472,-1570/2187), (1152921504606846978,1955/864), (1152921504606851072,-295/432), (1152921504607109120,-755/864), (1152921505680588801,65/72), (1152921506754330624,385/1944), (2305843009213693953,-3095/6912), (2305843010287435776,415/10368), (3458764513820540928,-2255/165888), (4722366482869645213697,-7/9), (4722366482870718955520,-14/27), (4723519404374252060672,163/648), (302231454903657293676546,-157/2592), (302231454903657293680640,23/432), (302231454903657293938688,67/864), (302231454903658367418369,-157/1944), (302231454903659441160192,-157/1944), (302232607825161900523521,13/384), (302232607825162974265344,77/5184), (302233760746666507370496,83/55296), (306953821386526938890240,-7/360), (604462909807314587353089,-157/103680), (604462909807315661094912,-157/51840), (604464062728819194200064,77/276480), (906694364710971881029632,-157/4147200), (1237940039285380274899124224,1/162)]), (delta 2 stage2,[(4096,-10/27), (262144,-25/27), (2147483648,160/243), (2305843009213693952,-5/216), (4722366482869645213696,1/9), (302231454903658367418368,4/81), (604462909807314587353088,1/1080)]), (delta 3 stage3,[(262144,-2/27)])]
theorem reduce8 (x : ℕ → A) (h6 : evalR 42 x (delta 6 stage6)=0) (h1 : evalR 42 x (delta 1 stage1)=0) (h0 : evalR 42 x (delta 0 stage0)=0) (h2 : evalR 42 x (delta 2 stage2)=0) (h3 : evalR 42 x (delta 3 stage3)=0) :
    evalR 42 x row8=0 ↔ evalR 42 x (delta 4 stage4)=0 :=
  pivot x row8 (4/81) 4 stage4 factors8 (by decide +kernel) (by decide +kernel) ⟨h6,h1,h0,h2,h3,True.intro⟩

end
end MF25.ReflectionSixthPacket.RatJet.Sixth.First

namespace MF25.ReflectionSixthPacket.RatJet.Sixth.First
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
variable {A : Type} [CommRing A] [Algebra ℚ A]

def factors1 : Factors := [(delta 7 stage7,[(1073741824,-1)]), (delta 1 stage1,[(1,40), (1152921504606846976,-15)]), (delta 0 stage0,[(1073741824,80/3), (302231454903657293676544,1)])]
theorem reduce1 (x : ℕ → A) (h7 : evalR 42 x (delta 7 stage7)=0) (h1 : evalR 42 x (delta 1 stage1)=0) (h0 : evalR 42 x (delta 0 stage0)=0) :
    evalR 42 x row1=0 ↔ evalR 42 x last1=0 := by
  rw [reduction x row1 last1 factors1 (by decide +kernel) ⟨h7,h1,h0,True.intro⟩]

def factors3 : Factors := [(delta 7 stage7,[(1,-12), (1073741824,5/2), (1152921504606846976,9/2)]), (delta 1 stage1,[(1,88), (1073741824,-40/3), (1152921504606846976,-33)]), (delta 0 stage0,[(1073741824,88/3), (302231454903657293676544,11/5)])]
theorem reduce3 (x : ℕ → A) (h7 : evalR 42 x (delta 7 stage7)=0) (h1 : evalR 42 x (delta 1 stage1)=0) (h0 : evalR 42 x (delta 0 stage0)=0) :
    evalR 42 x row3=0 ↔ evalR 42 x last3=0 := by
  rw [reduction x row3 last3 factors3 (by decide +kernel) ⟨h7,h1,h0,True.intro⟩]

end
end MF25.ReflectionSixthPacket.RatJet.Sixth.First

namespace MF25.ReflectionSixthPacket.RatJet.Sixth.First
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
variable {A : Type} [CommRing A] [Algebra ℚ A]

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

def back6 : Factors := [(delta 1 value1,[(0,-5/18)]), (delta 0 value0,[(0,1/6)])]
theorem resolve6 (x : ℕ → A) (h1 : evalR 42 x (delta 1 value1)=0) (h0 : evalR 42 x (delta 0 value0)=0) :
    evalR 42 x (delta 6 stage6)=0 ↔ evalR 42 x (delta 6 value6)=0 := by
  have eq := reduction x stage6 value6 back6 (by decide +kernel) ⟨h1,h0,True.intro⟩
  rw [delta_eval 6 (by decide),delta_eval 6 (by decide),eq]

end
end MF25.ReflectionSixthPacket.RatJet.Sixth.First

namespace MF25.ReflectionSixthPacket.RatJet.Sixth.First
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
      evalR 42 x (delta 6 value6)=0 ∧
      evalR 42 x (delta 1 value1)=0 ∧
      evalR 42 x (delta 0 value0)=0 ∧
      evalR 42 x (delta 2 value2)=0 ∧
      evalR 42 x (delta 9 value9)=0 ∧
      evalR 42 x (delta 3 value3)=0 ∧
      evalR 42 x (delta 8 value8)=0 ∧
      evalR 42 x (delta 4 value4)=0 ∧
      evalR 42 x last1=0 ∧
      evalR 42 x last3=0) := by
  constructor
  · rintro ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10⟩
    have h7 := (reduce0 x).mp r0
    have h6 := (reduce4 x h7).mp r4
    have h1 := (reduce9 x h7 h6).mp r9
    have h0 := (reduce2 x h1).mp r2
    have h2 := (reduce5 x h6 h1 h0).mp r5
    have h9 := (reduce6 x h7 h6 h1 h0 h2).mp r6
    have h3 := (reduce10 x h7 h6 h1 h0 h9).mp r10
    have h8 := (reduce7 x h7 h6 h1 h0 h2 h3).mp r7
    have h4 := (reduce8 x h6 h1 h0 h2 h3).mp r8
    have z1 := (reduce1 x h7 h1 h0).mp r1
    have z3 := (reduce3 x h7 h1 h0).mp r3
    have v4 : evalR 42 x (delta 4 value4)=0 := h4
    have v8 : evalR 42 x (delta 8 value8)=0 := h8
    have v3 : evalR 42 x (delta 3 value3)=0 := h3
    have v9 : evalR 42 x (delta 9 value9)=0 := (resolve9 x v3).mp h9
    have v2 : evalR 42 x (delta 2 value2)=0 := (resolve2 x v3).mp h2
    have v0 : evalR 42 x (delta 0 value0)=0 := h0
    have v1 : evalR 42 x (delta 1 value1)=0 := h1
    have v6 : evalR 42 x (delta 6 value6)=0 := (resolve6 x v1 v0).mp h6
    have v7 : evalR 42 x (delta 7 value7)=0 := h7
    exact ⟨v7,v6,v1,v0,v2,v9,v3,v8,v4,z1,z3⟩
  · rintro ⟨v7,v6,v1,v0,v2,v9,v3,v8,v4,z1,z3⟩
    have h4 : evalR 42 x (delta 4 stage4)=0 := v4
    have h8 : evalR 42 x (delta 8 stage8)=0 := v8
    have h3 : evalR 42 x (delta 3 stage3)=0 := v3
    have h9 : evalR 42 x (delta 9 stage9)=0 := (resolve9 x v3).mpr v9
    have h2 : evalR 42 x (delta 2 stage2)=0 := (resolve2 x v3).mpr v2
    have h0 : evalR 42 x (delta 0 stage0)=0 := v0
    have h1 : evalR 42 x (delta 1 stage1)=0 := v1
    have h6 : evalR 42 x (delta 6 stage6)=0 := (resolve6 x v1 v0).mpr v6
    have h7 : evalR 42 x (delta 7 stage7)=0 := v7
    have r0 := (reduce0 x).mpr h7
    have r4 := (reduce4 x h7).mpr h6
    have r9 := (reduce9 x h7 h6).mpr h1
    have r2 := (reduce2 x h1).mpr h0
    have r5 := (reduce5 x h6 h1 h0).mpr h2
    have r6 := (reduce6 x h7 h6 h1 h0 h2).mpr h9
    have r10 := (reduce10 x h7 h6 h1 h0 h9).mpr h3
    have r7 := (reduce7 x h7 h6 h1 h0 h2 h3).mpr h8
    have r8 := (reduce8 x h6 h1 h0 h2 h3).mpr h4
    have r1 := (reduce1 x h7 h1 h0).mpr z1
    have r3 := (reduce3 x h7 h1 h0).mpr z3
    exact ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10⟩
#print axioms all_pivots
end
end MF25.ReflectionSixthPacket.RatJet.Sixth.First

namespace MF25.ReflectionSixthPacket.RatJet.Sixth.First
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def vForm : Form :=
  (.add (.add (.add (.add (.scale (-55/81) (.mul (.mul (.mul (.input 5) (.input 5)) (.input 5)) (.input 5)))
        (.scale (5/128) (.mul (.mul (.mul (.input 5) (.input 5)) (.input 10)) (.input 10))))
        (.add (.scale (-35/1536) (.mul (.mul (.mul (.input 5) (.input 10)) (.input 10)) (.input 10)))
        (.add (.scale (2805/65536) (.mul (.mul (.mul (.input 10) (.input 10)) (.input 10)) (.input 10)))
        (.scale (-1/12) (.mul (.mul (.input 5) (.input 5)) (.input 12))))))
        (.add (.add (.scale (7/96) (.mul (.mul (.input 5) (.input 10)) (.input 12)))
        (.add (.scale (-187/1024) (.mul (.mul (.input 10) (.input 10)) (.input 12)))
        (.scale (1/10) (.mul (.input 12) (.input 12)))))
        (.add (.scale (-11/108) (.mul (.mul (.mul (.input 5) (.input 5)) (.input 5)) (.input 13)))
        (.add (.scale (3/1024) (.mul (.mul (.mul (.input 5) (.input 10)) (.input 10)) (.input 13)))
        (.scale (-7/8192) (.mul (.mul (.mul (.input 10) (.input 10)) (.input 10)) (.input 13)))))))
        (.add (.add (.add (.scale (-1/160) (.mul (.mul (.input 5) (.input 12)) (.input 13)))
        (.scale (7/2560) (.mul (.mul (.input 10) (.input 12)) (.input 13))))
        (.add (.scale (-11/1920) (.mul (.mul (.mul (.input 5) (.input 5)) (.input 13)) (.input 13)))
        (.add (.scale (9/163840) (.mul (.mul (.mul (.input 10) (.input 10)) (.input 13)) (.input 13)))
        (.scale (-3/25600) (.mul (.mul (.input 12) (.input 13)) (.input 13))))))
        (.add (.add (.scale (-11/76800) (.mul (.mul (.mul (.input 5) (.input 13)) (.input 13)) (.input 13)))
        (.add (.scale (-11/8192000) (.mul (.mul (.mul (.input 13) (.input 13)) (.input 13)) (.input 13)))
        (.scale (-1/12) (.mul (.input 5) (.input 15)))))
        (.add (.scale (13/64) (.mul (.input 10) (.input 15)))
        (.add (.scale (-1/320) (.mul (.input 13) (.input 15)))
        (.scale (-1/4) (.input 16)))))))

def lForm : Form := .add (.scale (8/24) (.input 11)) (.scale (-7/24) (.input 10))
def ee : Form := .mul (.input 5) (.input 5)
def ew : Form := .mul (.input 5) (.input 13)
def ww : Form := .mul (.input 13) (.input 13)
def lw : Form := .mul lForm (.input 13)

def fP : Form :=
  .add (.scale (1/360) (.add (.add (.scale 5920 ee) (.scale 480 ew)) (.scale 9 ww))) lw
def fQ : Form :=
  .add (.scale (1/600) (.add (.add (.scale 9200 ee) (.scale 1120 ew)) (.scale 33 ww))) (.scale (-1) lw)

variable {E : Type} [Field E] [CharZero E]

theorem solved_value (x : ℕ → E) : evalR 42 x value4 = vForm.eval x :=
  Form.literal x vForm value4 (by decide +kernel)

theorem test_value : vForm.eval (fill 0 0 testLabel) = -1/4 := by decide +kernel

theorem value_generic (x : ℕ → E) (hx : AlgebraicIndependent ℚ (x ∘ pos))
    (u v : ℚ) (he : x 5=algebraMap ℚ E (u/24)*(8*x 11-7*x 10))
    (hw : x 13=algebraMap ℚ E (v/24)*(8*x 11-7*x 10)) : evalR 42 x value4 ≠ 0 := by
  have h := label_nonzero u v vForm (by rw [test_value];norm_num) x hx
  rw [solved_value]
  have eq : vForm.eval x = vForm.eval (fill u v (x ∘ pos)) := by
    simp only [vForm,Form.eval,he,hw]
    rfl
  rw [eq]
  exact h

theorem lastP (x : ℕ → E) : evalR 42 x last1 = P (x 5) (x 13) (ell x) := by
  rw [Form.literal x fP last1 (by decide +kernel)]
  norm_num [fP,Form.eval,lw,lForm,ell,ee,ew,ww,P]; ring

theorem lastQ (x : ℕ → E) : evalR 42 x last3 = Q (x 5) (x 13) (ell x) := by
  rw [Form.literal x fQ last3 (by decide +kernel)]
  norm_num [fQ,Form.eval,lw,lForm,ell,ee,ew,ww,Q]; ring


theorem transverse (x : ℕ → E) (hx : AlgebraicIndependent ℚ (x ∘ pos))
    (hp : evalR 42 x last1=0) (hq : evalR 42 x last3=0) (hw : x 13≠0) :
    x 5≠0 ∧ evalR 42 x value4≠0 ∧ firstJac (x 5) (x 13) (ell x) ≠ 0 := by
  rw [lastP] at hp
  rw [lastQ] at hq
  refine ⟨(first_split hp hq hw).1,?_,first_simple hp hq hw⟩
  rcases (first_complete (ell_ne x hx)).mp ⟨hp,hq,hw⟩ with ⟨he,hw'⟩|⟨he,hw'⟩
  · apply value_generic x hx (1320/29) (-24200/29)
    · rw [he]; norm_num [ell]; ring
    · rw [hw']; norm_num [ell]; ring
  · apply value_generic x hx (-520/17) (33800/51)
    · rw [he]; norm_num [ell]; ring
    · rw [hw']; norm_num [ell]; ring

#print axioms solved_value
#print axioms test_value
#print axioms value_generic
#print axioms lastP
#print axioms lastQ
#print axioms transverse
end
end MF25.ReflectionSixthPacket.RatJet.Sixth.First

namespace MF25.ReflectionSixthPacket.RatJet.Sixth.First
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
  rw [delta_eval 7 (by decide),delta_eval 6 (by decide),delta_eval 1 (by decide),delta_eval 0 (by decide),delta_eval 2 (by decide),delta_eval 9 (by decide),delta_eval 3 (by decide),delta_eval 8 (by decide),delta_eval 4 (by decide)] at h
  simp only [sub_eq_zero] at h
  constructor
  · intro hr
    obtain ⟨v7,v6,v1,v0,v2,v9,v3,v8,v4,hp,hq⟩ := h.mp ⟨hr 0,hr 1,hr 2,hr 3,hr 4,hr 5,hr 6,hr 7,hr 8,hr 9,hr 10⟩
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
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h.mpr ⟨hv 7 (by decide),hv 6 (by decide),hv 1 (by decide),hv 0 (by decide),hv 2 (by decide),hv 9 (by decide),hv 3 (by decide),hv 8 (by decide),hv 4 (by decide),hp,hq⟩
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
end MF25.ReflectionSixthPacket.RatJet.Sixth.First
