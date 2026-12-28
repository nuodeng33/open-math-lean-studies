import SevenColumnBlock

/-! Simultaneous verification of the packed coefficient operations. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
open Radial (degreeAt)
noncomputable section
set_option maxRecDepth 7600
set_option maxHeartbeats 2300000

def half := val 211
def quarter := val 316

def fastArm (w : Fin 11 → Block) (d : Fin 13 → Block) (v : Block) : ℕ → Block
  | 0 => (d 10)
  | 1 => (d 9)
  | 2 => (((((d 0).mul ((d 1).mul (d 1))).add ((half.mul (d 1)).mul (d 2))).add ((quarter.mul ((d 2).mul (d 2))).mul v)).add (d 8))
  | 3 => (((((Block.val 2).mul (d 0)).mul (d 1)).add (half.mul (d 2))).add (d 7))
  | 4 => (((d 0).add (d 1)).add ((d 2).mul v))
  | 5 => (Block.val 1)
  | 6 => v
  | 12 => (d 11)
  | 13 => (((((((w 0).mul (d 8)).add ((w 2).mul (d 7))).add ((((Block.val 2).mul (d 0)).mul (d 1)).mul (d 3))).add ((half.mul (d 1)).mul (d 4))).add ((half.mul (d 2)).mul (d 3))).add (((half.mul (d 2)).mul (d 4)).mul v))
  | 14 => ((((((((((Block.val 2).mul (w 0)).mul (d 0)).mul (d 1)).add ((half.mul (w 0)).mul (d 2))).add ((w 1).mul (d 7))).add ((w 2).mul (d 1))).add (((w 2).mul (d 2)).mul v)).add (((Block.val 2).mul (d 0)).mul (d 3))).add (half.mul (d 4)))
  | 15 => ((((((((Block.val 2).mul (w 0)).mul (d 0)).add ((w 1).mul (d 1))).add (((w 1).mul (d 2)).mul v)).add (w 2)).add (d 3)).add ((d 4).mul v))
  | 16 => (((w 0).add (w 1)).add (((Block.val 2).mul (w 2)).mul v))
  | 17 => (((Block.val 2).mul (w 1)).mul v)
  | 24 => (((((d 0).mul ((d 3).mul (d 3))).add ((half.mul (d 3)).mul (d 4))).add ((quarter.mul ((d 4).mul (d 4))).mul v)).add (d 12))
  | 25 => (((((((((((((Block.val 2).mul (w 0)).mul (d 0)).mul (d 3)).add ((half.mul (w 0)).mul (d 4))).add ((w 2).mul (d 3))).add (((w 2).mul (d 4)).mul v)).add ((w 3).mul (d 8))).add ((w 5).mul (d 7))).add ((((Block.val 2).mul (d 0)).mul (d 1)).mul (d 5))).add ((half.mul (d 1)).mul (d 6))).add ((half.mul (d 2)).mul (d 5))).add (((half.mul (d 2)).mul (d 6)).mul v))
  | 26 => ((((((((((((((w 0).mul (w 0)).mul (d 0)).add ((w 0).mul (w 2))).add ((w 1).mul (d 3))).add (((w 1).mul (d 4)).mul v)).add (((w 2).mul (w 2)).mul v)).add ((((Block.val 2).mul (w 3)).mul (d 0)).mul (d 1))).add ((half.mul (w 3)).mul (d 2))).add ((w 4).mul (d 7))).add ((w 5).mul (d 1))).add (((w 5).mul (d 2)).mul v)).add (((Block.val 2).mul (d 0)).mul (d 5))).add (half.mul (d 6)))
  | 27 => (((((((((w 0).mul (w 1)).add ((((Block.val 2).mul (w 1)).mul (w 2)).mul v)).add (((Block.val 2).mul (w 3)).mul (d 0))).add ((w 4).mul (d 1))).add (((w 4).mul (d 2)).mul v)).add (w 5)).add (d 5)).add ((d 6).mul v))
  | 28 => ((((((w 1).mul (w 1)).mul v).add (w 3)).add (w 4)).add (((Block.val 2).mul (w 5)).mul v))
  | 29 => (((Block.val 2).mul (w 4)).mul v)
  | 36 => (((((((w 6).mul (d 8)).add ((w 7).mul (d 7))).add ((((Block.val 2).mul (d 0)).mul (d 3)).mul (d 5))).add ((half.mul (d 3)).mul (d 6))).add ((half.mul (d 4)).mul (d 5))).add (((half.mul (d 4)).mul (d 6)).mul v))
  | 37 => ((((((((((((((((((((Block.val 2).neg).mul (w 0)).mul (w 3)).mul (d 7)).add (((w 0).mul (w 4)).mul (d 7))).add ((((Block.val 2).mul (w 0)).mul (d 0)).mul (d 5))).add ((half.mul (w 0)).mul (d 6))).add (((w 1).mul (w 3)).mul (d 7))).add ((w 2).mul (d 5))).add (((w 2).mul (d 6)).mul v)).add ((((Block.val 2).mul (w 3)).mul (d 0)).mul (d 3))).add ((half.mul (w 3)).mul (d 4))).add ((w 5).mul (d 3))).add (((w 5).mul (d 4)).mul v)).add ((((Block.val 2).mul (w 6)).mul (d 0)).mul (d 1))).add ((half.mul (w 6)).mul (d 2))).add ((w 6).mul (d 7))).add ((w 7).mul (d 1))).add (((w 7).mul (d 2)).mul v))
  | 38 => (((((((((((((((((((((Block.val 2).mul (w 0)).mul (w 3)).mul (d 0)).sub ((((Block.val 2).mul (w 0)).mul (w 3)).mul (d 1))).sub (((((Block.val 2).mul (w 0)).mul (w 3)).mul (d 2)).mul v)).add (((w 0).mul (w 4)).mul (d 1))).add ((((w 0).mul (w 4)).mul (d 2)).mul v)).add ((w 0).mul (w 5))).add (((w 1).mul (w 3)).mul (d 1))).add ((((w 1).mul (w 3)).mul (d 2)).mul v)).add ((w 1).mul (d 5))).add (((w 1).mul (d 6)).mul v)).add ((w 2).mul (w 3))).add ((((Block.val 2).mul (w 2)).mul (w 5)).mul v)).add ((w 4).mul (d 3))).add (((w 4).mul (d 4)).mul v)).add (((Block.val 2).mul (w 6)).mul (d 0))).add ((w 6).mul (d 1))).add (((w 6).mul (d 2)).mul v)).add (w 7))
  | 39 => ((((((((((Block.val 2).neg).mul (w 0)).mul (w 3)).add (((Block.val 2).mul (w 0)).mul (w 4))).add (((Block.val 2).mul (w 1)).mul (w 3))).add ((((Block.val 2).mul (w 1)).mul (w 5)).mul v)).add ((((Block.val 2).mul (w 2)).mul (w 4)).mul v)).add ((Block.val 2).mul (w 6))).add (((Block.val 2).mul (w 7)).mul v))
  | 40 => (((((((((Block.val 4).neg).mul (w 0)).mul (w 3)).mul v).add ((((Block.val 2).mul (w 0)).mul (w 4)).mul v)).add ((((Block.val 2).mul (w 1)).mul (w 3)).mul v)).add ((((Block.val 2).mul (w 1)).mul (w 4)).mul v)).add (((Block.val 2).mul (w 6)).mul v))
  | 41 => (Block.val 0)
  | _ => val 0



theorem Check.sq {j : ℕ} {x : Block} {a b c : Jet} (h : Check j x a b c) :
    Check j (x.mul x) (a.mul a) (b.mul b) (c.mul c) := h.mul h

theorem checkArm {j : ℕ}
    {W : Fin 11 → Block} {D : Fin 13 → Block} {V : Block}
    {w f h : Fin 11 → Jet} {d g k : Fin 13 → Jet} {v r m : Jet}
    (hw : ∀ i, Check j (W i) (w i) (f i) (h i))
    (hd : ∀ i, Check j (D i) (d i) (g i) (k i)) (hv : Check j V v r m)
    {n : ℕ} (hn : n < 48) (he : degreeAt n ≤ 24) :
    Check j (fastArm W D V n) (Jet.fastArm w d v n)
      (Jet.fastArm f g r n) (Jet.fastArm h k m n) := by
  have hhalf := Check.val (j:=j) 211
  have hquarter := Check.val (j:=j) 316
  unfold degreeAt at he
  have h' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hd 10)
  · exact (hd 9)
  · exact (((((hd 0).mul ((hd 1).sq)).add ((hhalf.mul (hd 1)).mul (hd 2))).add ((hquarter.mul ((hd 2).sq)).mul hv)).add (hd 8))
  · exact (((((Check.val 2).mul (hd 0)).mul (hd 1)).add (hhalf.mul (hd 2))).add (hd 7))
  · exact (((hd 0).add (hd 1)).add ((hd 2).mul hv))
  · exact (Check.val 1)
  · exact hv
  · exact (hd 11)
  · exact (((((((hw 0).mul (hd 8)).add ((hw 2).mul (hd 7))).add ((((Check.val 2).mul (hd 0)).mul (hd 1)).mul (hd 3))).add ((hhalf.mul (hd 1)).mul (hd 4))).add ((hhalf.mul (hd 2)).mul (hd 3))).add (((hhalf.mul (hd 2)).mul (hd 4)).mul hv))
  · exact ((((((((((Check.val 2).mul (hw 0)).mul (hd 0)).mul (hd 1)).add ((hhalf.mul (hw 0)).mul (hd 2))).add ((hw 1).mul (hd 7))).add ((hw 2).mul (hd 1))).add (((hw 2).mul (hd 2)).mul hv)).add (((Check.val 2).mul (hd 0)).mul (hd 3))).add (hhalf.mul (hd 4)))
  · exact ((((((((Check.val 2).mul (hw 0)).mul (hd 0)).add ((hw 1).mul (hd 1))).add (((hw 1).mul (hd 2)).mul hv)).add (hw 2)).add (hd 3)).add ((hd 4).mul hv))
  · exact (((hw 0).add (hw 1)).add (((Check.val 2).mul (hw 2)).mul hv))
  · exact (((Check.val 2).mul (hw 1)).mul hv)
  · exact (((((hd 0).mul ((hd 3).sq)).add ((hhalf.mul (hd 3)).mul (hd 4))).add ((hquarter.mul ((hd 4).sq)).mul hv)).add (hd 12))
  · exact (((((((((((((Check.val 2).mul (hw 0)).mul (hd 0)).mul (hd 3)).add ((hhalf.mul (hw 0)).mul (hd 4))).add ((hw 2).mul (hd 3))).add (((hw 2).mul (hd 4)).mul hv)).add ((hw 3).mul (hd 8))).add ((hw 5).mul (hd 7))).add ((((Check.val 2).mul (hd 0)).mul (hd 1)).mul (hd 5))).add ((hhalf.mul (hd 1)).mul (hd 6))).add ((hhalf.mul (hd 2)).mul (hd 5))).add (((hhalf.mul (hd 2)).mul (hd 6)).mul hv))
  · exact ((((((((((((((hw 0).sq).mul (hd 0)).add ((hw 0).mul (hw 2))).add ((hw 1).mul (hd 3))).add (((hw 1).mul (hd 4)).mul hv)).add (((hw 2).sq).mul hv)).add ((((Check.val 2).mul (hw 3)).mul (hd 0)).mul (hd 1))).add ((hhalf.mul (hw 3)).mul (hd 2))).add ((hw 4).mul (hd 7))).add ((hw 5).mul (hd 1))).add (((hw 5).mul (hd 2)).mul hv)).add (((Check.val 2).mul (hd 0)).mul (hd 5))).add (hhalf.mul (hd 6)))
  · exact (((((((((hw 0).mul (hw 1)).add ((((Check.val 2).mul (hw 1)).mul (hw 2)).mul hv)).add (((Check.val 2).mul (hw 3)).mul (hd 0))).add ((hw 4).mul (hd 1))).add (((hw 4).mul (hd 2)).mul hv)).add (hw 5)).add (hd 5)).add ((hd 6).mul hv))
  · exact ((((((hw 1).sq).mul hv).add (hw 3)).add (hw 4)).add (((Check.val 2).mul (hw 5)).mul hv))
  · exact (((Check.val 2).mul (hw 4)).mul hv)
  · exact (((((((hw 6).mul (hd 8)).add ((hw 7).mul (hd 7))).add ((((Check.val 2).mul (hd 0)).mul (hd 3)).mul (hd 5))).add ((hhalf.mul (hd 3)).mul (hd 6))).add ((hhalf.mul (hd 4)).mul (hd 5))).add (((hhalf.mul (hd 4)).mul (hd 6)).mul hv))
  · exact ((((((((((((((((((((Check.val 2).neg).mul (hw 0)).mul (hw 3)).mul (hd 7)).add (((hw 0).mul (hw 4)).mul (hd 7))).add ((((Check.val 2).mul (hw 0)).mul (hd 0)).mul (hd 5))).add ((hhalf.mul (hw 0)).mul (hd 6))).add (((hw 1).mul (hw 3)).mul (hd 7))).add ((hw 2).mul (hd 5))).add (((hw 2).mul (hd 6)).mul hv)).add ((((Check.val 2).mul (hw 3)).mul (hd 0)).mul (hd 3))).add ((hhalf.mul (hw 3)).mul (hd 4))).add ((hw 5).mul (hd 3))).add (((hw 5).mul (hd 4)).mul hv)).add ((((Check.val 2).mul (hw 6)).mul (hd 0)).mul (hd 1))).add ((hhalf.mul (hw 6)).mul (hd 2))).add ((hw 6).mul (hd 7))).add ((hw 7).mul (hd 1))).add (((hw 7).mul (hd 2)).mul hv))
  · exact (((((((((((((((((((((Check.val 2).mul (hw 0)).mul (hw 3)).mul (hd 0)).sub ((((Check.val 2).mul (hw 0)).mul (hw 3)).mul (hd 1))).sub (((((Check.val 2).mul (hw 0)).mul (hw 3)).mul (hd 2)).mul hv)).add (((hw 0).mul (hw 4)).mul (hd 1))).add ((((hw 0).mul (hw 4)).mul (hd 2)).mul hv)).add ((hw 0).mul (hw 5))).add (((hw 1).mul (hw 3)).mul (hd 1))).add ((((hw 1).mul (hw 3)).mul (hd 2)).mul hv)).add ((hw 1).mul (hd 5))).add (((hw 1).mul (hd 6)).mul hv)).add ((hw 2).mul (hw 3))).add ((((Check.val 2).mul (hw 2)).mul (hw 5)).mul hv)).add ((hw 4).mul (hd 3))).add (((hw 4).mul (hd 4)).mul hv)).add (((Check.val 2).mul (hw 6)).mul (hd 0))).add ((hw 6).mul (hd 1))).add (((hw 6).mul (hd 2)).mul hv)).add (hw 7))
  · exact ((((((((((Check.val 2).neg).mul (hw 0)).mul (hw 3)).add (((Check.val 2).mul (hw 0)).mul (hw 4))).add (((Check.val 2).mul (hw 1)).mul (hw 3))).add ((((Check.val 2).mul (hw 1)).mul (hw 5)).mul hv)).add ((((Check.val 2).mul (hw 2)).mul (hw 4)).mul hv)).add ((Check.val 2).mul (hw 6))).add (((Check.val 2).mul (hw 7)).mul hv))
  · exact (((((((((Check.val 4).neg).mul (hw 0)).mul (hw 3)).mul hv).add ((((Check.val 2).mul (hw 0)).mul (hw 4)).mul hv)).add ((((Check.val 2).mul (hw 1)).mul (hw 3)).mul hv)).add ((((Check.val 2).mul (hw 1)).mul (hw 4)).mul hv)).add (((Check.val 2).mul (hw 6)).mul hv))
  · exact (Check.val 0)

def sampleJ (z : Input Block) (v : Block) (i : ℕ) :=
  fastArm z.1 (fun j => (z.2.1 j).add (v.mul (z.2.2.1 j))) v i

def j2 (z : Input Block) (i : ℕ) :=
  half.mul (((sampleJ z (val 1) i).add (sampleJ z (val 1).neg i)).sub
    ((val 2).mul (sampleJ z (val 0) i)))

def j3 (z : Input Block) (i : ℕ) :=
  (val 351).mul ((((sampleJ z (val 2) i).sub ((val 3).mul (sampleJ z (val 1) i))).add
    ((val 3).mul (sampleJ z (val 0) i))).sub (sampleJ z (val 1).neg i))

def j1 (z : Input Block) (i : ℕ) :=
  (half.mul ((sampleJ z (val 1) i).sub (sampleJ z (val 1).neg i))).sub (j3 z i)

def lower (z : Input Block) (i : ℕ) :=
  ((sampleJ z (val 0) i).sub (z.2.2.2.2.mul (j2 z i))).sub
    ((z.2.2.2.1.mul z.2.2.2.2).mul (j3 z i))

def upper (z : Input Block) (i : ℕ) :=
  (((j1 z i).add (z.2.2.2.1.mul (j2 z i))).add
    (((z.2.2.2.1.mul z.2.2.2.1).sub z.2.2.2.2).mul (j3 z i))).sub
      ((z.1 8).mul (lower z i))


structure CheckInput (j : ℕ) (x : Input Block) (a b c : Input Jet) : Prop where
  w : ∀ i, Check j (x.1 i) (a.1 i) (b.1 i) (c.1 i)
  l : ∀ i, Check j (x.2.1 i) (a.2.1 i) (b.2.1 i) (c.2.1 i)
  r : ∀ i, Check j (x.2.2.1 i) (a.2.2.1 i) (b.2.2.1 i) (c.2.2.1 i)
  s : Check j x.2.2.2.1 a.2.2.2.1 b.2.2.2.1 c.2.2.2.1
  p : Check j x.2.2.2.2 a.2.2.2.2 b.2.2.2.2 c.2.2.2.2

variable {j : ℕ} {x : Input Block} {f g r : Input Jet}

theorem CheckInput.factors (h : CheckInput j x f g r) {i : ℕ} (hi : i < 48) (he : degreeAt i ≤ 24) :
    Check j (lower x i) (Jet.lower f i) (Jet.lower g i) (Jet.lower r i) ∧
    Check j (upper x i) (Jet.upper f i) (Jet.upper g i) (Jet.upper r i) := by
  have hs {v : Block} {a b c : Jet} (hv : Check j v a b c) :
      Check j (sampleJ x v i) (Jet.sampleJ f a i) (Jet.sampleJ g b i) (Jet.sampleJ r c i) :=
    checkArm h.w (fun t => (h.l t).add (hv.mul (h.r t))) hv hi he
  have a := hs (Check.val 0)
  have b := hs (Check.val 1)
  have c := hs (Check.val 1).neg
  have d := hs (Check.val 2)
  have A := (Check.val 211).mul ((b.add c).sub ((Check.val 2).mul a))
  have B := (Check.val 351).mul (((d.sub ((Check.val 3).mul b)).add ((Check.val 3).mul a)).sub c)
  have D := ((Check.val 211).mul (b.sub c)).sub B
  have G := (a.sub (h.p.mul A)).sub ((h.s.mul h.p).mul B)
  exact ⟨G,((D.add (h.s.mul A)).add ((h.s.sq.sub h.p).mul B)).sub ((h.w 8).mul G)⟩

#print axioms checkArm
#print axioms CheckInput.factors
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace.Block
