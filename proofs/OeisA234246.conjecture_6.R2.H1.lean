import OMAReductions.R_OeisA234246_conjecture_6_R2

/-! One kernel computation finds `k` and `m` for every `n ≤ 100`. -/

set_option synthInstance.maxSize 1000 in
theorem OMA.solution : OMA.R_OeisA234246_conjecture_6_R2.H1 := fun n h a b hN =>
  have ⟨k, hk, g, m, _, e⟩ := (by decide +kernel : ∀ n < 101, 7 < n → n ≠ 10 → n ≠ 19 → ∃ k < n, 0 < k ∧ ∃ m < 15, k.totient + (n - k).totient = m * (m + 1)) n (by omega) h a b
  ⟨k, g, hk, m, e⟩
