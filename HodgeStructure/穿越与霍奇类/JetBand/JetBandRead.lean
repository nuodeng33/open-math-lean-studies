import JetBandMatching

namespace JetBand

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {F : Layers A} {G : Layers B} {H : Layers C}
variable {D : Step F G} {E : Step G H} {m p : ℕ}
variable {Z : Type*} [AddCommGroup Z]

/-- The ordinary coefficient in position p kills the first power
of the ideal and vertical boundaries. -/
structure Reading (D : Step F G) (p : ℕ) (Z : Type*) [AddCommGroup Z] where
  val : B →+ Z
  vanish : ∀ x, x ∈ G.val p 1 → val x = 0
  down : ∀ x, val (D.v p x) = 0

def read (L : Reading D p Z) : (ℕ → B) →+ Z :=
  ⟨⟨fun x => L.val (x p), map_zero L.val⟩, fun _ _ => map_add L.val _ _⟩

theorem read_zero (L : Reading D p Z) (hm : 2 ≤ m) (hp : 2 ≤ p)
    {z : ℕ → B} (hz : z ∈ band G (line m p)) : read L z = 0 :=
  L.vanish _ (G.anti _ _ _ (residual_positive hm hp).1 (hz p))

theorem high_previous (hm : 2 ≤ m) (hp : 2 ≤ p) : 2 ≤ low m p (p-1) := by
  apply le_min _ (residual_positive hm hp).2
  rw [order,show p - (p-1) = 1 by omega,Nat.mul_one]
  exact hm

theorem read_diff (L : Reading D p Z) (hm : 2 ≤ m) (hp : 2 ≤ p)
    {v : ℕ → A} (hv : v ∈ band F (low m p)) : read L (diff D v) = 0 := by
  obtain _|j := p
  · omega
  change L.val (diff D v (j+1)) = 0
  rw [diff_succ,map_add,L.down,zero_add]
  have hl : 2 ≤ low m (j+1) j := high_previous hm hp
  exact L.vanish _ (G.anti _ _ _ (show 1 ≤ low m (j+1) j - 1 by omega)
    (D.across _ _ _ (hv j)))

theorem read_agree (L : Reading D p Z) (hm : 2 ≤ m) (hp : 2 ≤ p)
    {x t v} (hv : v ∈ band F (low m p))
    (h : x - diff D v - t ∈ band G (line m p)) :
    read L x = read L t := by
  have he := read_zero L hm hp h
  rw [map_sub,map_sub,read_diff L hm hp hv,sub_zero] at he
  exact sub_eq_zero.mp he

theorem to_tail (R : Rows D E) (hm : 2 ≤ m) (hp : 2 ≤ p)
    {x : ℕ → B} (hx : x ∈ band G (order m p)) (he : diff E x = 0) :
    ∃ v ∈ band F (low m p), x - diff D v ∈ band G (tail m p) := by
  have h : x ∈ band G (low m p) :=
    band_le G (a := low m p) (fun _ => min_le_left _ _) hx
  exact row_exact R (low_descends hm p) (tail_descends m p)
    (low_to_tail hm hp) h (by rw [he]; exact (band H _).zero_mem)

end JetBand
