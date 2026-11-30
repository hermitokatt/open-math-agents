import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R2

/-! One kernel search over nonincreasing 5-tuples below 9 covers every `N ≤ 300`. -/

open PollocksConjecture in
theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_R2.H1 := fun N hN =>
  have ⟨a, _, b, _, c, _, d, _, e, _, h⟩ := (by decide +kernel : ∀ N < 301, ∃ a < 9, ∃ b < a + 1, ∃ c < b + 1, ∃ d < c + 1, ∃ e < d + 1, N = tetrahedral a + tetrahedral b + tetrahedral c + tetrahedral d + tetrahedral e) N (by omega)
  ⟨![a, b, c, d, e], by rw [h, Fin.sum_univ_five]; rfl⟩
