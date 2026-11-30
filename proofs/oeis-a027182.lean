import OMAStatements.S_oeis_a027182
import Mathlib

-- Credit: @hermitokatt (Lean proof with Claude Code)

/-!
Proof of R. J. Mathar's recurrence for A027182 (self-convolution of the rows of A027170).

1. `t(n, k) = 2 C(n+2, k+1) + C(n, k)` (Pascal), and `t(n, n-k) = t(n, k)` (symmetry), so
   `a(n) = Σ_k (t(n, k) - 4)^2`.
2. With `Σ C(n, k) = 2^n`, `Σ C(n, k)^2 = C(2n, n)`, the shifted versions for row `n+2`, and
   Vandermonde `Σ C(n+2, k+1) C(n, k) = C(2n+2, n+1)`, this gives
   `a(n) = 4 C(2n+4, n+2) + 4 C(2n+2, n+1) + C(2n, n) - 72·2^n + 16n + 40`.
3. For `n = m + 6` the recurrence is an explicit linear combination of these closed forms and
   `(k+1) C(2k+2, k+1) = 2(2k+1) C(2k, k)`.
-/

namespace OMA.A027182Proof

open OMA.S_oeis_a027182

/-- The central binomial coefficient `C(2k, k)`. -/
def B (k : ℕ) : ℤ := ((2 * k).choose k : ℤ)

theorem t00 : t 0 0 = 5 := by decide

theorem t_eq (n k : ℕ) : t n k = 2 * ((n + 2).choose (k + 1) : ℤ) + (n.choose k : ℤ) := by
  unfold t
  rw [show n + 2 = n + 1 + 1 by ring, Nat.choose_succ_succ' (n + 1) k]
  push_cast
  ring

theorem t_symm (n k : ℕ) (hk : k ≤ n) : t n (n - k) = t n k := by
  unfold t
  rw [Nat.choose_symm_of_eq_add (show n + 2 = (n - k + 1) + (k + 1) by omega),
    Nat.choose_symm_of_eq_add (show n + 1 = (n - k) + (k + 1) by omega),
    Nat.choose_symm_of_eq_add (show n + 1 = (n - k + 1) + k by omega),
    Nat.choose_symm_of_eq_add (show n = (n - k) + k by omega)]
  ring

theorem s1 (n : ℕ) : ∑ k ∈ Finset.range (n + 1), ((n + 2).choose (k + 1) : ℤ) = 2 ^ (n + 2) - 2 := by
  have e := Nat.sum_range_choose (n + 2)
  rw [show n + 2 + 1 = n + 1 + 1 + 1 by ring, Finset.sum_range_succ', Finset.sum_range_succ] at e
  have hc : (n + 2).choose (n + 1 + 1) = 1 := Nat.choose_self (n + 2)
  rw [hc, Nat.choose_zero_right] at e
  have e' : (∑ k ∈ Finset.range (n + 1), ((n + 2).choose (k + 1) : ℤ)) + 1 + 1 = 2 ^ (n + 2) := by
    exact_mod_cast e
  linear_combination e'

theorem s2 (n : ℕ) : ∑ k ∈ Finset.range (n + 1), ((n + 2).choose (k + 1) : ℤ) ^ 2 = B (n + 2) - 2 := by
  have e := Nat.sum_range_choose_sq (n + 2)
  rw [show n + 2 + 1 = n + 1 + 1 + 1 by ring, Finset.sum_range_succ', Finset.sum_range_succ] at e
  have hc : (n + 2).choose (n + 1 + 1) = 1 := Nat.choose_self (n + 2)
  rw [hc, Nat.choose_zero_right] at e
  have e' : (∑ k ∈ Finset.range (n + 1), ((n + 2).choose (k + 1) : ℤ) ^ 2) + 1 ^ 2 + 1 ^ 2 = B (n + 2) := by
    unfold B
    exact_mod_cast e
  linear_combination e'

theorem s3 (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((n + 2).choose (k + 1) : ℤ) * (n.choose k : ℤ) = B (n + 1) := by
  have e := Nat.add_choose_eq (n + 2) n (n + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (n + 2).choose i * n.choose j),
    Finset.sum_range_succ'] at e
  have z : n.choose (n + 1 - 0) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp only [z, mul_zero, add_zero] at e
  rw [show n + 2 + n = 2 * (n + 1) by ring] at e
  unfold B
  rw [e]
  push_cast
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [Nat.choose_symm (by omega : k ≤ n)]

theorem s4 (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) = 2 ^ n := by
  exact_mod_cast Nat.sum_range_choose n

theorem s5 (n : ℕ) : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ 2 = B n := by
  unfold B
  exact_mod_cast Nat.sum_range_choose_sq n

/-- Closed form: `a(n) = 4 C(2n+4, n+2) + 4 C(2n+2, n+1) + C(2n, n) - 72·2^n + 16n + 40`. -/
theorem aC (n : ℕ) : a n = 4 * B (n + 2) + 4 * B (n + 1) + B n - 72 * 2 ^ n + 16 * (n : ℤ) + 40 := by
  have hT : ∀ k ∈ Finset.range (n + 1), T n k * T n (n - k) =
      4 * ((n + 2).choose (k + 1) : ℤ) ^ 2 + 4 * (((n + 2).choose (k + 1) : ℤ) * (n.choose k : ℤ))
        + (n.choose k : ℤ) ^ 2 - 16 * ((n + 2).choose (k + 1) : ℤ) - 8 * (n.choose k : ℤ) + 16 := by
    intro k hk
    rw [Finset.mem_range] at hk
    unfold T
    rw [t_symm n k (by omega), t00, t_eq]
    ring
  unfold a
  rw [Finset.sum_congr rfl hT]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have e1 := s1 n
  have e2 := s2 n
  have e3 := s3 n
  have e4 := s4 n
  have e5 := s5 n
  push_cast
  linear_combination 4 * e2 + 4 * e3 + e5 - 16 * e1 - 8 * e4

theorem bstep (k : ℕ) : ((k : ℤ) + 1) * B (k + 1) = 2 * (2 * (k : ℤ) + 1) * B k := by
  unfold B
  have := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
  exact_mod_cast this

end OMA.A027182Proof

open OMA.S_oeis_a027182 OMA.A027182Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a027182.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega,
    show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
  have r1 := aC (m + 1)
  rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at r1
  have r2 := aC (m + 2)
  rw [show m + 2 + 2 = m + 4 by ring, show m + 2 + 1 = m + 3 by ring] at r2
  have r3 := aC (m + 3)
  rw [show m + 3 + 2 = m + 5 by ring, show m + 3 + 1 = m + 4 by ring] at r3
  have r4 := aC (m + 4)
  rw [show m + 4 + 2 = m + 6 by ring, show m + 4 + 1 = m + 5 by ring] at r4
  have r5 := aC (m + 5)
  rw [show m + 5 + 2 = m + 7 by ring, show m + 5 + 1 = m + 6 by ring] at r5
  have r6 := aC (m + 6)
  rw [show m + 6 + 2 = m + 8 by ring, show m + 6 + 1 = m + 7 by ring] at r6
  have b1 := bstep (m + 1)
  rw [show m + 1 + 1 = m + 2 by ring] at b1
  have b2 := bstep (m + 2)
  rw [show m + 2 + 1 = m + 3 by ring] at b2
  have b3 := bstep (m + 3)
  rw [show m + 3 + 1 = m + 4 by ring] at b3
  have b4 := bstep (m + 4)
  rw [show m + 4 + 1 = m + 5 by ring] at b4
  have b5 := bstep (m + 5)
  rw [show m + 5 + 1 = m + 6 by ring] at b5
  have b6 := bstep (m + 6)
  rw [show m + 6 + 1 = m + 7 by ring] at b6
  have b7 := bstep (m + 7)
  rw [show m + 7 + 1 = m + 8 by ring] at b7
  push_cast at r1 r2 r3 r4 r5 r6 b1 b2 b3 b4 b5 b6 b7 ⊢
  linear_combination (2*(m:ℤ) + 16) * r6 + (-17*(m:ℤ) - 125) * r5 + (47*(m:ℤ) + 318) * r4 + (-44*(m:ℤ) - 298) * r3 + (56 - 4*(m:ℤ)) * r2 + (16*(m:ℤ) + 24) * r1 + (8) * b7 + (-28) * b6 + (10) * b5 + (35) * b4 + (-5) * b3 + (-16) * b2 + (-4) * b1
