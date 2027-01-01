import WordPrice

namespace KSPrice

variable {K F : Type} [CommRing K] [CommRing F] [IsDomain F]
variable {I : Type} [DecidableEq I] {k r : ℕ}

def rowChange (a : I) (v : I → K) (i j : I) : K :=
  (if i = j then 1 else 0) - (if i = a then v j else 0)

theorem rowIntegral (L : Subring K) (a : I) (q : K) (hq : q ∈ L) (v : I → K)
    (h : ∀ j, q * v j ∈ L) (i j : I) :
    q ^ (if i = a then 1 else 0 : ℕ) * rowChange a v i j ∈ L := by
  have he : (if i = j then (1:K) else 0) ∈ L := by
    split
    · exact L.one_mem
    · exact L.zero_mem
  by_cases hi : i = a
  · simp only [rowChange, hi, ite_true, pow_one,mul_sub]
    rw [hi] at he
    exact L.sub_mem (L.mul_mem hq he) (h j)
  · simp only [rowChange, hi, ite_false, pow_zero,one_mul,sub_zero]
    exact he

theorem uniform [Fintype I] (L : Subring K) (π : L) (e : ℕ) (hr : 0 < r) (t : Fin r ↪ I)
    (v : Fin r → I → K) (hv : ∀ i j, (π:K)^e * v i j ∈ L)
    (x : (Fin k → I) → K) (hx : ∀ w, x w ∈ L)
    (z : (Fin k → I) → K)
    (hz : ∀ i, transform (rowChange (t i) (v i)) x = z) (w : Fin k → I) :
    (π:K)^(e*(k/r)) * z w ∈ L := by
  rw [pow_mul]
  exact common L hr t ((π:K)^e) (L.pow_mem π.property _) _ (fun i =>
    rowIntegral L (t i) _ (L.pow_mem π.property _) (v i) (hv i)) x hx z hz w

theorem leadingUnit (L : Subring K) (φ : L →+* F) (π u a : L) (e m : ℕ)
    (hπ : φ π = 0) (hu : φ u ≠ 0) (ha : φ a ≠ 0)
    (y : K) (hy : (π:K)^e * y = u) (d : ℕ) (hd : d < e*m) :
    (π:K)^d * (a:K) * y^m ∉ L := by
  intro h
  let z : L := ⟨_,h⟩
  have he : π^(e*m-d) * z = a * u^m := by
    apply Subtype.ext
    change (π:K)^(e*m-d) * ((π:K)^d * (a:K) * y^m) = (a:K) * (u:K)^m
    rw [← hy,mul_pow, ← pow_mul]
    calc
      _ = (a:K) * ((π:K)^(e*m-d+d) * y^m) := by rw [pow_add]; ring
      _ = _ := by rw [Nat.sub_add_cancel (le_of_lt hd)]
  have he' := congrArg φ he
  rw [map_mul,map_pow,hπ,zero_pow (Nat.sub_ne_zero_of_lt hd),zero_mul,
      map_mul,map_pow] at he'
  exact mul_ne_zero ha (pow_ne_zero m hu) he'.symm

end KSPrice