import QuestBlocks

namespace Quest
def scaleWord (x s : Nat) : List Nat :=
    (List.range 5).map (fun j => J₅ (6+128*x) j * s % 114)

def reaches (x : Nat) (w : List Nat) : Prop :=
   ∃ s : Nat, Nat.gcd s 114 = 1 ∧ (scaleWord x s).Perm w

def forbids (x : Nat) : Prop :=
    reaches x [1,25,54,57,91] ∨ reaches x [1,38,48,50,91] ∨
    reaches x [1,32,50,54,91]

theorem identify {x : Nat} (h : special x = true) :
    forbids x ∨ reaches x [1,25,43,57,102] := by
  simp only [special,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with ((rfl|rfl)|rfl)|rfl
  · exact .inl (.inl ⟨85,by decide,by decide +kernel⟩)
  · exact .inr ⟨55,by decide,by decide +kernel⟩
  · exact .inl (.inr (.inl ⟨103,by decide,by decide +kernel⟩))
  exact .inl (.inr (.inr ⟨85,by decide,by decide +kernel⟩))

theorem keyBlock {u v a b c d : Nat} (hu : u ∈ unitList)
    (i j k : Fin 19) (hij : i.val ≤ j.val)
    (w₁ w₂ w₃ w₄ r : Nat) (hr : r=1 ∨ r=2)
    (h₁ : w₁ = 1+6*i.val) (h₂ : w₂ = 1+6*j.val) (h₃ : w₃ = r+6*k.val)
    (h₄ : w₄ = close 114 6 w₁ w₂ w₃)
    (order : (r=1 → w₂ ≤ w₃) ∧ (r≠1 → w₃ ≤ w₄))
    (left : ∀ t, violates 114 6 w₁ w₂ w₃ w₄ t = false)
    (hv : v=1 ∨ v=2) (ha : 0<a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hd : d < 114)
    (hs : v+a+b+c+d=228 ∨ v+a+b+c+d=342)
    (q : quality v + quality a + quality b + quality c + quality d = 13)
    (ok : ∀ t, violates 114 v a b c d t = false)
    (balance : ∀ t ∈ unitList, ageSum (6+128*code w₁ w₂ w₃ w₄) (t*u) +
                        (v*t%114+a*t%114+b*t%114+c*t%114+d*t%114) = 570)
    (no : ¬forbids (code w₁ w₂ w₃ w₄)) :
    reaches (code w₁ w₂ w₃ w₄) [1,25,43,57,102] := by
  have h := normalized i j k hij _ _ _ _ _ hr h₁ h₂ h₃ h₄ order left
  exact (identify (four h hu hv ha hab hbc hcd hd hs q ok balance)).resolve_left no

end Quest
