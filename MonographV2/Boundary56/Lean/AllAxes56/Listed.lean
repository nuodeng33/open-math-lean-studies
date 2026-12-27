module

public import AllAxes56.Reduce

/-! Exactly one signed box at each odd index, and two at each even index. -/
@[expose] public section
namespace AllAxes56
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

def Listed : Prop :=
    ((((((AxisBox 6 (-1) ∧
         AxisBox 6 1) ∧
        (AxisBox 7 1 ∧
         AxisBox 8 (-1))) ∧
       ((AxisBox 8 1 ∧
         AxisBox 9 1) ∧
        (AxisBox 10 (-1) ∧
         (AxisBox 10 1 ∧
          AxisBox 11 1)))) ∧
      (((AxisBox 12 (-1) ∧
         AxisBox 12 1) ∧
        (AxisBox 13 1 ∧
         AxisBox 14 (-1))) ∧
       ((AxisBox 14 1 ∧
         AxisBox 15 1) ∧
        (AxisBox 16 (-1) ∧
         (AxisBox 16 1 ∧
          AxisBox 17 1))))) ∧
     ((((AxisBox 18 (-1) ∧
         AxisBox 18 1) ∧
        (AxisBox 19 1 ∧
         AxisBox 20 (-1))) ∧
       ((AxisBox 20 1 ∧
         AxisBox 21 1) ∧
        (AxisBox 22 (-1) ∧
         (AxisBox 22 1 ∧
          AxisBox 23 1)))) ∧
      (((AxisBox 24 (-1) ∧
         AxisBox 24 1) ∧
        (AxisBox 25 1 ∧
         (AxisBox 26 (-1) ∧
          AxisBox 26 1))) ∧
       ((AxisBox 27 1 ∧
         AxisBox 28 (-1)) ∧
        (AxisBox 28 1 ∧
         (AxisBox 29 1 ∧
          AxisBox 30 (-1))))))) ∧
    (((((AxisBox 30 1 ∧
         AxisBox 31 1) ∧
        (AxisBox 32 (-1) ∧
         AxisBox 32 1)) ∧
       ((AxisBox 33 1 ∧
         AxisBox 34 (-1)) ∧
        (AxisBox 34 1 ∧
         (AxisBox 35 1 ∧
          AxisBox 36 (-1))))) ∧
      (((AxisBox 36 1 ∧
         AxisBox 37 1) ∧
        (AxisBox 38 (-1) ∧
         AxisBox 38 1)) ∧
       ((AxisBox 39 1 ∧
         AxisBox 40 (-1)) ∧
        (AxisBox 40 1 ∧
         (AxisBox 41 1 ∧
          AxisBox 42 (-1)))))) ∧
     ((((AxisBox 42 1 ∧
         AxisBox 43 1) ∧
        (AxisBox 44 (-1) ∧
         AxisBox 44 1)) ∧
       ((AxisBox 45 1 ∧
         AxisBox 46 (-1)) ∧
        (AxisBox 46 1 ∧
         (AxisBox 47 1 ∧
          AxisBox 48 (-1))))) ∧
      (((AxisBox 48 1 ∧
         AxisBox 49 1) ∧
        (AxisBox 50 (-1) ∧
         (AxisBox 50 1 ∧
          AxisBox 51 1))) ∧
       ((AxisBox 52 (-1) ∧
         AxisBox 52 1) ∧
        (AxisBox 53 1 ∧
         (AxisBox 54 (-1) ∧
          AxisBox 54 1)))))))

theorem listed_table (boxes : Listed) : AxisTable := by
  obtain ⟨⟨⟨⟨⟨⟨hJ06N,hJ06P⟩,⟨hJ07P,hJ08N⟩⟩,⟨⟨hJ08P,hJ09P⟩,⟨hJ10N,⟨hJ10P,hJ11P⟩⟩⟩⟩,⟨⟨⟨hJ12N,hJ12P⟩,⟨hJ13P,hJ14N⟩⟩,⟨⟨hJ14P,hJ15P⟩,⟨hJ16N,⟨hJ16P,hJ17P⟩⟩⟩⟩⟩,⟨⟨⟨⟨hJ18N,hJ18P⟩,⟨hJ19P,hJ20N⟩⟩,⟨⟨hJ20P,hJ21P⟩,⟨hJ22N,⟨hJ22P,hJ23P⟩⟩⟩⟩,⟨⟨⟨hJ24N,hJ24P⟩,⟨hJ25P,⟨hJ26N,hJ26P⟩⟩⟩,⟨⟨hJ27P,hJ28N⟩,⟨hJ28P,⟨hJ29P,hJ30N⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨hJ30P,hJ31P⟩,⟨hJ32N,hJ32P⟩⟩,⟨⟨hJ33P,hJ34N⟩,⟨hJ34P,⟨hJ35P,hJ36N⟩⟩⟩⟩,⟨⟨⟨hJ36P,hJ37P⟩,⟨hJ38N,hJ38P⟩⟩,⟨⟨hJ39P,hJ40N⟩,⟨hJ40P,⟨hJ41P,hJ42N⟩⟩⟩⟩⟩,⟨⟨⟨⟨hJ42P,hJ43P⟩,⟨hJ44N,hJ44P⟩⟩,⟨⟨hJ45P,hJ46N⟩,⟨hJ46P,⟨hJ47P,hJ48N⟩⟩⟩⟩,⟨⟨⟨hJ48P,hJ49P⟩,⟨hJ50N,⟨hJ50P,hJ51P⟩⟩⟩,⟨⟨hJ52N,hJ52P⟩,⟨hJ53P,⟨hJ54N,hJ54P⟩⟩⟩⟩⟩⟩⟩ := boxes
  intro j hj h54
  interval_cases j
  · exact ⟨hJ06P,fun _ => hJ06N⟩
  · exact ⟨hJ07P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ08P,fun _ => hJ08N⟩
  · exact ⟨hJ09P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ10P,fun _ => hJ10N⟩
  · exact ⟨hJ11P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ12P,fun _ => hJ12N⟩
  · exact ⟨hJ13P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ14P,fun _ => hJ14N⟩
  · exact ⟨hJ15P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ16P,fun _ => hJ16N⟩
  · exact ⟨hJ17P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ18P,fun _ => hJ18N⟩
  · exact ⟨hJ19P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ20P,fun _ => hJ20N⟩
  · exact ⟨hJ21P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ22P,fun _ => hJ22N⟩
  · exact ⟨hJ23P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ24P,fun _ => hJ24N⟩
  · exact ⟨hJ25P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ26P,fun _ => hJ26N⟩
  · exact ⟨hJ27P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ28P,fun _ => hJ28N⟩
  · exact ⟨hJ29P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ30P,fun _ => hJ30N⟩
  · exact ⟨hJ31P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ32P,fun _ => hJ32N⟩
  · exact ⟨hJ33P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ34P,fun _ => hJ34N⟩
  · exact ⟨hJ35P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ36P,fun _ => hJ36N⟩
  · exact ⟨hJ37P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ38P,fun _ => hJ38N⟩
  · exact ⟨hJ39P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ40P,fun _ => hJ40N⟩
  · exact ⟨hJ41P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ42P,fun _ => hJ42N⟩
  · exact ⟨hJ43P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ44P,fun _ => hJ44N⟩
  · exact ⟨hJ45P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ46P,fun _ => hJ46N⟩
  · exact ⟨hJ47P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ48P,fun _ => hJ48N⟩
  · exact ⟨hJ49P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ50P,fun _ => hJ50N⟩
  · exact ⟨hJ51P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ52P,fun _ => hJ52N⟩
  · exact ⟨hJ53P,fun h => False.elim (by rw [Nat.even_iff] at h; omega)⟩
  · exact ⟨hJ54P,fun _ => hJ54N⟩

#print axioms listed_table
end AllAxes56
