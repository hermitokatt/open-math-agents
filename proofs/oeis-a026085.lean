import OMAStatements.S_oeis_a026085
import Mathlib

-- Credit: @hermitokatt (Lean proof with Claude Code)

/-!
Proof of R. J. Mathar's recurrence for A026085 (integer walks from 0 to 2, first three steps ±1).

1. Splitting an integer walk at its last step gives the recursions
   `xz (L+1) y = xz L (y-1) + xz L (y+1)` (a `±1` step) and
   `xz (L+1) y = xz L (y-1) + xz L y + xz L (y+1)` (a step in {-1, 0, 1}).
2. Hence, after the first 3 step(s) `±1`, the count is a binomially weighted sum of trinomial
   coefficients `T L d` (with `T (L+1) d = T L (d-1) + T L d + T L (d+1)`).
3. The row relation `(L+d+1) T(L,d+1) + d T(L,d) - (L-d+1) T(L,d-1) = 0` expresses all values
   through `T(m,0)` and `T(m,1)`; each recurrence, multiplied by a positive polynomial `D(m)`, is
   an explicit linear combination of these relations (checked by `linear_combination`).
-/

namespace OMA.A026085Proof

open OMA.S_oeis_a026085

/-- Integer walks on `N` positions from `h` to `y`: steps with index `≤ k` are `±1`, later steps
are in `{-1, 0, 1}`. -/
def Y (k N : ℕ) (h y : ℤ) : Set (Fin N → ℤ) :=
  {s | (∀ i : Fin N, i.val = 0 → s i = h) ∧
       (∀ i : Fin N, i.val = N - 1 → s i = y) ∧
       (∀ i j : Fin N, j.val = i.val + 1 → j.val ≤ k → |s j - s i| = 1) ∧
       (∀ i j : Fin N, j.val = i.val + 1 → k < j.val → |s j - s i| ≤ 1)}

/-- Extend a walk on `L+1` positions by a last value `y`. -/
def ext (L : ℕ) (y : ℤ) (t : Fin (L + 1) → ℤ) : Fin (L + 2) → ℤ :=
  fun i => if h : i.val < L + 1 then t ⟨i.val, h⟩ else y

theorem ext_inj (L : ℕ) (y : ℤ) : Function.Injective (ext L y) := by
  intro t t' h
  funext i
  have := congrFun h ⟨i.val, by omega⟩
  simpa [ext, i.isLt] using this

theorem stepY (k N : ℕ) (h y : ℤ) (s : Fin N → ℤ) (hs : s ∈ Y k N h y) :
    ∀ v (hv : v < N), h - v ≤ s ⟨v, hv⟩ ∧ s ⟨v, hv⟩ ≤ h + v := by
  intro v
  induction v with
  | zero => intro hv; have := hs.1 ⟨0, hv⟩ rfl; omega
  | succ v ih =>
    intro hv
    have e := ih (by omega)
    have d : |s ⟨v + 1, hv⟩ - s ⟨v, by omega⟩| ≤ 1 := by
      by_cases hk : v + 1 ≤ k
      · exact (hs.2.2.1 ⟨v, by omega⟩ ⟨v + 1, hv⟩ rfl hk).le
      · exact hs.2.2.2 ⟨v, by omega⟩ ⟨v + 1, hv⟩ rfl (show k < v + 1 by omega)
    rw [abs_le] at d
    omega

theorem Y_finite (k N : ℕ) (h y : ℤ) : (Y k N h y).Finite := by
  apply (Set.Finite.pi (t := fun _ : Fin N => Set.Icc (h - N) (h + N))
    (fun _ => Set.finite_Icc _ _)).subset
  intro s hs
  simp only [Set.mem_univ_pi, Set.mem_Icc]
  intro i
  have := stepY k N h y s hs i.val i.isLt
  simp only [Fin.eta] at this
  have hi := i.isLt
  omega

theorem Y_one (k : ℕ) (h y : ℤ) : (Y k 1 h y).ncard = if y = h then 1 else 0 := by
  split_ifs with hy
  · have : Y k 1 h y = {fun _ => h} := by
      ext s
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hs; funext i; exact hs.1 i (by have := i.isLt; omega)
      · rintro rfl
        exact ⟨fun _ _ => rfl, fun _ _ => hy.symm,
          fun i j hij _ => absurd hij (by have := j.isLt; omega),
          fun i j hij _ => absurd hij (by have := j.isLt; omega)⟩
    rw [this, Set.ncard_singleton]
  · have : Y k 1 h y = ∅ := by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hs
      exact hy ((hs.2.1 0 (by simp)).symm.trans (hs.1 0 rfl))
    rw [this, Set.ncard_empty]

theorem mem_Y_succ (k L : ℕ) (h y : ℤ) (s : Fin (L + 2) → ℤ) :
    s ∈ Y k (L + 2) h y ↔ ∃ z t, t ∈ Y k (L + 1) h z ∧
      (L + 1 ≤ k → |y - z| = 1) ∧ (k < L + 1 → |y - z| ≤ 1) ∧ ext L y t = s := by
  constructor
  · rintro ⟨h0, hN, h1, h2⟩
    refine ⟨s ⟨L, by omega⟩, fun i => s ⟨i.val, by omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro i hi; exact h0 _ hi
    · intro i hi; exact congrArg s (Fin.ext (by simp at hi ⊢; omega))
    · intro i j hij hj; exact h1 _ _ hij hj
    · intro i j hij hj; exact h2 _ _ hij hj
    · intro hk
      have e := h1 ⟨L, by omega⟩ ⟨L + 1, by omega⟩ rfl hk
      rwa [hN ⟨L + 1, by omega⟩ (by simp)] at e
    · intro hk
      have e := h2 ⟨L, by omega⟩ ⟨L + 1, by omega⟩ rfl hk
      rwa [hN ⟨L + 1, by omega⟩ (by simp)] at e
    · funext i
      by_cases hi : i.val < L + 1
      · simp [ext, hi]
      · simp only [ext, hi, dite_false]
        exact (hN i (by omega)).symm
  · rintro ⟨z, t, ⟨h0, hN, h1, h2⟩, hz1, hz2, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [ext, show i.val < L + 1 by omega, dite_true]
      exact h0 _ hi
    · intro i hi
      simp only [ext, show ¬ i.val < L + 1 by omega, dite_false]
    · intro i j hij hj
      by_cases hjl : j.val < L + 1
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true]
        exact h1 ⟨i.val, by omega⟩ ⟨j.val, hjl⟩ hij hj
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true, dite_false]
        rw [hN ⟨i.val, by omega⟩ (by simp; omega)]
        exact hz1 (by omega)
    · intro i j hij hj
      by_cases hjl : j.val < L + 1
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true]
        exact h2 ⟨i.val, by omega⟩ ⟨j.val, hjl⟩ hij hj
      · simp only [ext, hjl, show i.val < L + 1 by omega, dite_true, dite_false]
        rw [hN ⟨i.val, by omega⟩ (by simp; omega)]
        exact hz2 (by omega)

theorem Y_M (k L : ℕ) (hk : k < L + 1) (h y : ℤ) :
    Y k (L + 2) h y = ext L y '' Y k (L + 1) h (y - 1) ∪ ext L y '' Y k (L + 1) h y ∪
      ext L y '' Y k (L + 1) h (y + 1) := by
  ext s
  rw [mem_Y_succ]
  constructor
  · rintro ⟨z, t, ht, -, hz, rfl⟩
    have : z = y - 1 ∨ z = y ∨ z = y + 1 := by
      have := hz hk; rw [abs_le] at this; omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨t, ht, rfl⟩)
    · exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro ((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨y - 1, t, ht, fun h' => absurd h' (by omega), fun _ => by rw [abs_le]; omega, rfl⟩
    · exact ⟨y, t, ht, fun h' => absurd h' (by omega), fun _ => by rw [abs_le]; omega, rfl⟩
    · exact ⟨y + 1, t, ht, fun h' => absurd h' (by omega), fun _ => by rw [abs_le]; omega, rfl⟩

theorem Y_P (k L : ℕ) (hk : L + 1 ≤ k) (h y : ℤ) :
    Y k (L + 2) h y = ext L y '' Y k (L + 1) h (y - 1) ∪ ext L y '' Y k (L + 1) h (y + 1) := by
  ext s
  rw [mem_Y_succ]
  constructor
  · rintro ⟨z, t, ht, hz, -, rfl⟩
    have : z = y - 1 ∨ z = y + 1 := by
      have := hz hk; rw [abs_eq zero_le_one] at this; omega
    rcases this with rfl | rfl
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨y - 1, t, ht, fun _ => by rw [abs_eq zero_le_one]; omega,
        fun h' => absurd h' (by omega), rfl⟩
    · exact ⟨y + 1, t, ht, fun _ => by rw [abs_eq zero_le_one]; omega,
        fun h' => absurd h' (by omega), rfl⟩

theorem disjY (k L : ℕ) (h y z w : ℤ) (hzw : z ≠ w) :
    Disjoint (ext L y '' Y k (L + 1) h z) (ext L y '' Y k (L + 1) h w) := by
  rw [Set.disjoint_left]
  rintro s ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
  have e1 := congrFun e ⟨L, by omega⟩
  simp only [ext, show L < L + 1 by omega, dite_true] at e1
  rw [ht.2.1 ⟨L, by omega⟩ (by simp), ht'.2.1 ⟨L, by omega⟩ (by simp)] at e1
  exact hzw e1.symm

/-- `xz k L h y`: the number of integer walks of length `L` from `h` to `y`. -/
noncomputable def xz (k L : ℕ) (h y : ℤ) : ℕ := (Y k (L + 1) h y).ncard

theorem zlen0 (k : ℕ) (h y : ℤ) : xz k 0 h y = if y = h then 1 else 0 := Y_one k h y

theorem zM (k L : ℕ) (hk : k < L + 1) (h y : ℤ) :
    xz k (L + 1) h y = xz k L h (y - 1) + xz k L h y + xz k L h (y + 1) := by
  unfold xz
  have fA := (Y_finite k (L + 1) h (y - 1)).image (ext L y)
  have fB := (Y_finite k (L + 1) h y).image (ext L y)
  have fC := (Y_finite k (L + 1) h (y + 1)).image (ext L y)
  have dAB := disjY k L h y (y - 1) y (by omega)
  have dAC := disjY k L h y (y - 1) (y + 1) (by omega)
  have dBC := disjY k L h y y (y + 1) (by omega)
  rw [Y_M k L hk h y,
    Set.ncard_union_eq (Set.disjoint_union_left.2 ⟨dAC, dBC⟩) (fA.union fB) fC,
    Set.ncard_union_eq dAB fA fB, Set.ncard_image_of_injective _ (ext_inj _ _),
    Set.ncard_image_of_injective _ (ext_inj _ _), Set.ncard_image_of_injective _ (ext_inj _ _)]

theorem zP (k L : ℕ) (hk : L + 1 ≤ k) (h y : ℤ) :
    xz k (L + 1) h y = xz k L h (y - 1) + xz k L h (y + 1) := by
  unfold xz
  rw [Y_P k L hk h y, Set.ncard_union_eq (disjY k L h y (y - 1) (y + 1) (by omega))
    ((Y_finite _ _ _ _).image _) ((Y_finite _ _ _ _).image _),
    Set.ncard_image_of_injective _ (ext_inj _ _), Set.ncard_image_of_injective _ (ext_inj _ _)]

/-- Trinomial coefficients: `T L d` is the coefficient of `x^d` in `(x⁻¹ + 1 + x)^L`. -/
def T : ℕ → ℤ → ℤ
  | 0, d => if d = 0 then 1 else 0
  | L + 1, d => T L (d - 1) + T L d + T L (d + 1)

theorem T_zero (d : ℤ) : T 0 d = if d = 0 then 1 else 0 := rfl

theorem T_succ (L : ℕ) (d : ℤ) : T (L + 1) d = T L (d - 1) + T L d + T L (d + 1) := rfl

theorem T_succ' (L : ℕ) (d a b : ℤ) (ha : a = d - 1) (hb : b = d + 1) :
    T (L + 1) d = T L a + T L d + T L b := by
  subst ha hb; exact T_succ L d

theorem T_symm (L : ℕ) : ∀ d, T L (-d) = T L d := by
  induction L with
  | zero => intro d; simp [T_zero]
  | succ L ih =>
    intro d
    rw [T_succ, T_succ, show -d - 1 = -(d + 1) by ring, show -d + 1 = -(d - 1) by ring, ih, ih, ih]
    ring

theorem T_symm' (L : ℕ) (d e : ℤ) (h : e = -d) : T L e = T L d := by rw [h, T_symm]

/-- The row relation `(L+d+1) T(L,d+1) + d T(L,d) - (L-d+1) T(L,d-1) = 0`. -/
theorem T_rel (L : ℕ) : ∀ d : ℤ,
    ((L : ℤ) + d + 1) * T L (d + 1) + d * T L d - ((L : ℤ) - d + 1) * T L (d - 1) = 0 := by
  induction L with
  | zero =>
    intro d
    simp only [T_zero]
    split_ifs <;> omega
  | succ L ih =>
    intro d
    have h1 := ih (d + 1)
    have h0 := ih d
    have hm := ih (d - 1)
    rw [T_succ' L (d + 1) d (d + 2) (by ring) (by ring), T_succ' L d (d - 1) (d + 1) rfl rfl,
      T_succ' L (d - 1) (d - 2) d (by ring) (by ring)]
    rw [show d + 1 + 1 = d + 2 by ring, show d + 1 - 1 = d by ring] at h1
    rw [show d - 1 + 1 = d by ring, show d - 1 - 1 = d - 2 by ring] at hm
    push_cast
    linear_combination h1 + h0 + hm

theorem T_rel' (L : ℕ) (d e f : ℤ) (he : e = d + 1) (hf : f = d - 1) :
    ((L : ℤ) + d + 1) * T L e + d * T L d - ((L : ℤ) - d + 1) * T L f = 0 := by
  subst he hf; exact T_rel L d

theorem TU (l : ℕ) : T (l + 1) 0 = T l 0 + 2 * T l 1 := by
  rw [T_succ' l 0 (-1) 1 (by norm_num) (by norm_num), T_symm' l 1 (-1) (by norm_num)]; ring

theorem TV (l : ℕ) : T (l + 1) 1 = T l 0 + T l 1 + T l 2 :=
  T_succ' l 1 0 2 (by norm_num) (by norm_num)

theorem T_relZ (l : ℕ) (L : ℤ) (hL : L = l) (c d e : ℤ) (hd : d = c + 1) (he : e = c - 1) :
    (L + c + 1) * T l d + c * T l c - (L - c + 1) * T l e = 0 := by
  subst hL; exact T_rel' l c d e hd he

theorem Zb1 (k : ℕ) (hk : 1 ≤ k) : ∀ (y a b : ℤ), a = y - 1 → b = y + 1 →
    (xz k 1 0 y : ℤ) = T 0 a + T 0 b := by
  intro y a b ha hb
  rw [zP k 0 (by omega) 0 y, Nat.cast_add, zlen0, zlen0, T_zero, T_zero]
  split_ifs <;> omega

theorem Zb2 (k : ℕ) (hk : 2 ≤ k) : ∀ (y a c b : ℤ), a = y - 2 → c = y → b = y + 2 →
    (xz k 2 0 y : ℤ) = T 0 a + 2 * T 0 c + T 0 b := by
  intro y a c b ha hc hb
  rw [zP k 1 (by omega) 0 y, Nat.cast_add, Zb1 k (by omega) (y - 1) a c (by omega) (by omega),
    Zb1 k (by omega) (y + 1) c b (by omega) (by omega)]
  ring

theorem Zb3 (k : ℕ) (hk : 3 ≤ k) : ∀ (y a b c d : ℤ), a = y - 3 → b = y - 1 → c = y + 1 →
    d = y + 3 → (xz k 3 0 y : ℤ) = T 0 a + 3 * T 0 b + 3 * T 0 c + T 0 d := by
  intro y a b c d ha hb hc hd
  rw [zP k 2 (by omega) 0 y, Nat.cast_add, Zb2 k (by omega) (y - 1) a b c (by omega) (by omega) (by omega),
    Zb2 k (by omega) (y + 1) b c d (by omega) (by omega) (by omega)]
  ring

/-- After the first three steps `±1`, the walks grow like trinomial rows. -/
theorem ZK (L : ℕ) : ∀ (y a b c d : ℤ), a = y - 3 → b = y - 1 → c = y + 1 → d = y + 3 →
    (xz 3 (L + 3) 0 y : ℤ) = T L a + 3 * T L b + 3 * T L c + T L d := by
  induction L with
  | zero => exact Zb3 3 le_rfl
  | succ L ih =>
    intro y a b c d ha hb hc hd
    show (xz 3 (L + 3 + 1) 0 y : ℤ) = _
    rw [zM 3 (L + 3) (by omega) 0 y, Nat.cast_add, Nat.cast_add,
      ih (y - 1) (a - 1) (b - 1) (c - 1) (d - 1) (by omega) (by omega) (by omega) (by omega),
      ih y a b c d ha hb hc hd,
      ih (y + 1) (a + 1) (b + 1) (c + 1) (d + 1) (by omega) (by omega) (by omega) (by omega),
      T_succ L a, T_succ L b, T_succ L c, T_succ L d]
    ring

theorem walks_eq (n : ℕ) : walks n = Y 3 (n + 1) 0 2 := by
  ext s
  constructor
  · rintro ⟨h0, hN, h1, h2⟩
    exact ⟨h0, fun i hi => hN i (by omega), h1, h2⟩
  · rintro ⟨h0, hN, h1, h2⟩
    exact ⟨h0, fun i hi => hN i (by omega), h1, h2⟩

theorem a_closed (L : ℕ) : a (L + 3) = T L (-1) + 3 * T L 1 + 3 * T L 3 + T L 5 := by
  unfold a
  rw [walks_eq]
  change ((xz 3 (L + 3) 0 2 : ℕ) : ℤ) = _
  exact ZK L 2 (-1) 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end OMA.A026085Proof

open OMA.S_oeis_a026085 OMA.A026085Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a026085.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have h0 : a (m + 8) = T (m + 5) (-1) + 3 * T (m + 5) 1 + 3 * T (m + 5) 3 + T (m + 5) 5 := a_closed (m + 5)
  have h1 : a (m + 8 - 1) = T (m + 4) (-1) + 3 * T (m + 4) 1 + 3 * T (m + 4) 3 + T (m + 4) 5 := by
    rw [show m + 8 - 1 = m + 4 + 3 by omega]; exact a_closed (m + 4)
  have h2 : a (m + 8 - 2) = T (m + 3) (-1) + 3 * T (m + 3) 1 + 3 * T (m + 3) 3 + T (m + 3) 5 := by
    rw [show m + 8 - 2 = m + 3 + 3 by omega]; exact a_closed (m + 3)
  have h3 : a (m + 8 - 3) = T (m + 2) (-1) + 3 * T (m + 2) 1 + 3 * T (m + 2) 3 + T (m + 2) 5 := by
    rw [show m + 8 - 3 = m + 2 + 3 by omega]; exact a_closed (m + 2)
  have h4 : a (m + 8 - 4) = T (m + 1) (-1) + 3 * T (m + 1) 1 + 3 * T (m + 1) 3 + T (m + 1) 5 := by
    rw [show m + 8 - 4 = m + 1 + 3 by omega]; exact a_closed (m + 1)
  have h5 : a (m + 8 - 5) = T m (-1) + 3 * T m 1 + 3 * T m 3 + T m 5 := by
    rw [show m + 8 - 5 = m + 3 by omega]; exact a_closed (m)
  rw [h0, h1, h2, h3, h4, h5]
  have r0_2 := T_relZ (m) (m : ℤ) (by omega) 1 2 0 (by norm_num) (by norm_num)
  have r0_3 := T_relZ (m) (m : ℤ) (by omega) 2 3 1 (by norm_num) (by norm_num)
  have r0_4 := T_relZ (m) (m : ℤ) (by omega) 3 4 2 (by norm_num) (by norm_num)
  have r0_5 := T_relZ (m) (m : ℤ) (by omega) 4 5 3 (by norm_num) (by norm_num)
  have z0_1 := T_symm' (m) 1 (-1) (by norm_num)
  have u1 : T (m + 1) 0 = T m 0 + 2 * T m 1 := TU (m)
  have v1 : T (m + 1) 1 = T m 0 + T m 1 + T m 2 := TV (m)
  have r1_2 := T_relZ (m + 1) ((m : ℤ) + 1) (by omega) 1 2 0 (by norm_num) (by norm_num)
  have r1_3 := T_relZ (m + 1) ((m : ℤ) + 1) (by omega) 2 3 1 (by norm_num) (by norm_num)
  have r1_4 := T_relZ (m + 1) ((m : ℤ) + 1) (by omega) 3 4 2 (by norm_num) (by norm_num)
  have r1_5 := T_relZ (m + 1) ((m : ℤ) + 1) (by omega) 4 5 3 (by norm_num) (by norm_num)
  have z1_1 := T_symm' (m + 1) 1 (-1) (by norm_num)
  have u2 : T (m + 2) 0 = T (m + 1) 0 + 2 * T (m + 1) 1 := TU (m + 1)
  have v2 : T (m + 2) 1 = T (m + 1) 0 + T (m + 1) 1 + T (m + 1) 2 := TV (m + 1)
  have r2_2 := T_relZ (m + 2) ((m : ℤ) + 2) (by omega) 1 2 0 (by norm_num) (by norm_num)
  have r2_3 := T_relZ (m + 2) ((m : ℤ) + 2) (by omega) 2 3 1 (by norm_num) (by norm_num)
  have r2_4 := T_relZ (m + 2) ((m : ℤ) + 2) (by omega) 3 4 2 (by norm_num) (by norm_num)
  have r2_5 := T_relZ (m + 2) ((m : ℤ) + 2) (by omega) 4 5 3 (by norm_num) (by norm_num)
  have z2_1 := T_symm' (m + 2) 1 (-1) (by norm_num)
  have u3 : T (m + 3) 0 = T (m + 2) 0 + 2 * T (m + 2) 1 := TU (m + 2)
  have v3 : T (m + 3) 1 = T (m + 2) 0 + T (m + 2) 1 + T (m + 2) 2 := TV (m + 2)
  have r3_2 := T_relZ (m + 3) ((m : ℤ) + 3) (by omega) 1 2 0 (by norm_num) (by norm_num)
  have r3_3 := T_relZ (m + 3) ((m : ℤ) + 3) (by omega) 2 3 1 (by norm_num) (by norm_num)
  have r3_4 := T_relZ (m + 3) ((m : ℤ) + 3) (by omega) 3 4 2 (by norm_num) (by norm_num)
  have r3_5 := T_relZ (m + 3) ((m : ℤ) + 3) (by omega) 4 5 3 (by norm_num) (by norm_num)
  have z3_1 := T_symm' (m + 3) 1 (-1) (by norm_num)
  have u4 : T (m + 4) 0 = T (m + 3) 0 + 2 * T (m + 3) 1 := TU (m + 3)
  have v4 : T (m + 4) 1 = T (m + 3) 0 + T (m + 3) 1 + T (m + 3) 2 := TV (m + 3)
  have r4_2 := T_relZ (m + 4) ((m : ℤ) + 4) (by omega) 1 2 0 (by norm_num) (by norm_num)
  have r4_3 := T_relZ (m + 4) ((m : ℤ) + 4) (by omega) 2 3 1 (by norm_num) (by norm_num)
  have r4_4 := T_relZ (m + 4) ((m : ℤ) + 4) (by omega) 3 4 2 (by norm_num) (by norm_num)
  have r4_5 := T_relZ (m + 4) ((m : ℤ) + 4) (by omega) 4 5 3 (by norm_num) (by norm_num)
  have z4_1 := T_symm' (m + 4) 1 (-1) (by norm_num)
  have u5 : T (m + 5) 0 = T (m + 4) 0 + 2 * T (m + 4) 1 := TU (m + 4)
  have v5 : T (m + 5) 1 = T (m + 4) 0 + T (m + 4) 1 + T (m + 4) 2 := TV (m + 4)
  have r5_2 := T_relZ (m + 5) ((m : ℤ) + 5) (by omega) 1 2 0 (by norm_num) (by norm_num)
  have r5_3 := T_relZ (m + 5) ((m : ℤ) + 5) (by omega) 2 3 1 (by norm_num) (by norm_num)
  have r5_4 := T_relZ (m + 5) ((m : ℤ) + 5) (by omega) 3 4 2 (by norm_num) (by norm_num)
  have r5_5 := T_relZ (m + 5) ((m : ℤ) + 5) (by omega) 4 5 3 (by norm_num) (by norm_num)
  have z5_1 := T_symm' (m + 5) 1 (-1) (by norm_num)
  push_cast
  have hD : (1 * ((m : ℤ) + 3) * ((m : ℤ) + 4) * ((m : ℤ) + 5) * ((m : ℤ) + 6) * ((m : ℤ) + 7) * ((m : ℤ) + 8) * ((m : ℤ) + 9) : ℤ) ≠ 0 := by positivity
  refine (mul_eq_zero.mp ?_).resolve_left hD
  linear_combination (-254016 - 622440 * (m : ℤ) - 473580 * (m : ℤ) ^ 2 - 179312 * (m : ℤ) ^ 3 - 38184 * (m : ℤ) ^ 4 - 4640 * (m : ℤ) ^ 5 - 300 * (m : ℤ) ^ 6 - 8 * (m : ℤ) ^ 7) * r0_2
      + (-544320 - 1095336 * (m : ℤ) - 786204 * (m : ℤ) ^ 2 - 288528 * (m : ℤ) ^ 3 - 60060 * (m : ℤ) ^ 4 - 7164 * (m : ℤ) ^ 5 - 456 * (m : ℤ) ^ 6 - 12 * (m : ℤ) ^ 7) * r0_3
      + (108864 + 204552 * (m : ℤ) + 127548 * (m : ℤ) ^ 2 + 36960 * (m : ℤ) ^ 3 + 5496 * (m : ℤ) ^ 4 + 408 * (m : ℤ) ^ 5 + 12 * (m : ℤ) ^ 6) * r0_4
      + (-108864 - 231768 * (m : ℤ) - 178686 * (m : ℤ) ^ 2 - 68847 * (m : ℤ) ^ 3 - 14736 * (m : ℤ) ^ 4 - 1782 * (m : ℤ) ^ 5 - 114 * (m : ℤ) ^ 6 - 3 * (m : ℤ) ^ 7) * r0_5
      + (-544320 - 1267704 * (m : ℤ) - 1125198 * (m : ℤ) ^ 2 - 522921 * (m : ℤ) ^ 3 - 142527 * (m : ℤ) ^ 4 - 23646 * (m : ℤ) ^ 5 - 2352 * (m : ℤ) ^ 6 - 129 * (m : ℤ) ^ 7 - 3 * (m : ℤ) ^ 8) * z0_1
      + (1378944 + 3643344 * (m : ℤ) + 3713904 * (m : ℤ) ^ 2 + 1936468 * (m : ℤ) ^ 3 + 581080 * (m : ℤ) ^ 4 + 104656 * (m : ℤ) ^ 5 + 11176 * (m : ℤ) ^ 6 + 652 * (m : ℤ) ^ 7 + 16 * (m : ℤ) ^ 8) * u1
      + (-1378944 - 3389328 * (m : ℤ) - 3091464 * (m : ℤ) ^ 2 - 1462888 * (m : ℤ) ^ 3 - 401768 * (m : ℤ) ^ 4 - 66472 * (m : ℤ) ^ 5 - 6536 * (m : ℤ) ^ 6 - 352 * (m : ℤ) ^ 7 - 8 * (m : ℤ) ^ 8) * v1
      + (217728 + 481680 * (m : ℤ) + 312840 * (m : ℤ) ^ 2 + 94884 * (m : ℤ) ^ 3 + 14868 * (m : ℤ) ^ 4 + 1164 * (m : ℤ) ^ 5 + 36 * (m : ℤ) ^ 6) * r1_2
      + (-834624 - 1616616 * (m : ℤ) - 1181676 * (m : ℤ) ^ 2 - 442640 * (m : ℤ) ^ 3 - 93996 * (m : ℤ) ^ 4 - 11444 * (m : ℤ) ^ 5 - 744 * (m : ℤ) ^ 6 - 20 * (m : ℤ) ^ 7) * r1_3
      + (145152 + 260640 * (m : ℤ) + 167496 * (m : ℤ) ^ 2 + 51484 * (m : ℤ) ^ 3 + 8164 * (m : ℤ) ^ 4 + 644 * (m : ℤ) ^ 5 + 20 * (m : ℤ) ^ 6) * r1_4
      + (-181440 - 362088 * (m : ℤ) - 274530 * (m : ℤ) ^ 2 - 106229 * (m : ℤ) ^ 3 - 23076 * (m : ℤ) ^ 4 - 2846 * (m : ℤ) ^ 5 - 186 * (m : ℤ) ^ 6 - 5 * (m : ℤ) ^ 7) * r1_5
      + (-1088640 - 2353968 * (m : ℤ) - 2009268 * (m : ℤ) ^ 2 - 911904 * (m : ℤ) ^ 3 - 244685 * (m : ℤ) ^ 4 - 40152 * (m : ℤ) ^ 5 - 3962 * (m : ℤ) ^ 6 - 216 * (m : ℤ) ^ 7 - 5 * (m : ℤ) ^ 8) * z1_1
      + (2032128 + 4398912 * (m : ℤ) + 3955680 * (m : ℤ) ^ 2 + 1932544 * (m : ℤ) ^ 3 + 563152 * (m : ℤ) ^ 4 + 100672 * (m : ℤ) ^ 5 + 10816 * (m : ℤ) ^ 6 + 640 * (m : ℤ) ^ 7 + 16 * (m : ℤ) ^ 8) * u2
      + (-870912 - 1454976 * (m : ℤ) - 1036296 * (m : ℤ) ^ 2 - 403800 * (m : ℤ) ^ 3 - 91824 * (m : ℤ) ^ 4 - 12048 * (m : ℤ) ^ 5 - 840 * (m : ℤ) ^ 6 - 24 * (m : ℤ) ^ 7) * v2
      + (4354560 + 6016896 * (m : ℤ) + 3474984 * (m : ℤ) ^ 2 + 1089856 * (m : ℤ) ^ 3 + 200912 * (m : ℤ) ^ 4 + 21792 * (m : ℤ) ^ 5 + 1288 * (m : ℤ) ^ 6 + 32 * (m : ℤ) ^ 7) * r2_2
      + (6386688 + 8274816 * (m : ℤ) + 4490400 * (m : ℤ) ^ 2 + 1327424 * (m : ℤ) ^ 3 + 231456 * (m : ℤ) ^ 4 + 23840 * (m : ℤ) ^ 5 + 1344 * (m : ℤ) ^ 6 + 32 * (m : ℤ) ^ 7) * r2_3
      + (-967680 - 1124736 * (m : ℤ) - 526880 * (m : ℤ) ^ 2 - 127488 * (m : ℤ) ^ 3 - 16832 * (m : ℤ) ^ 4 - 1152 * (m : ℤ) ^ 5 - 32 * (m : ℤ) ^ 6) * r2_4
      + (1451520 + 1929024 * (m : ℤ) + 1071504 * (m : ℤ) ^ 2 + 322952 * (m : ℤ) ^ 3 + 57120 * (m : ℤ) ^ 4 + 5936 * (m : ℤ) ^ 5 + 336 * (m : ℤ) ^ 6 + 8 * (m : ℤ) ^ 7) * r2_5
      + (10160640 + 14954688 * (m : ℤ) + 9429552 * (m : ℤ) ^ 2 + 3332168 * (m : ℤ) ^ 3 + 722792 * (m : ℤ) ^ 4 + 98672 * (m : ℤ) ^ 5 + 8288 * (m : ℤ) ^ 6 + 392 * (m : ℤ) ^ 7 + 8 * (m : ℤ) ^ 8) * z2_1
      + (-36868608 - 57928896 * (m : ℤ) - 39033552 * (m : ℤ) ^ 2 - 14738288 * (m : ℤ) ^ 3 - 3412432 * (m : ℤ) ^ 4 - 496416 * (m : ℤ) ^ 5 - 44336 * (m : ℤ) ^ 6 - 2224 * (m : ℤ) ^ 7 - 48 * (m : ℤ) ^ 8) * u3
      + (30191616 + 45939456 * (m : ℤ) + 30022368 * (m : ℤ) ^ 2 + 11016136 * (m : ℤ) ^ 3 + 2483904 * (m : ℤ) ^ 4 + 352592 * (m : ℤ) ^ 5 + 30784 * (m : ℤ) ^ 6 + 1512 * (m : ℤ) ^ 7 + 32 * (m : ℤ) ^ 8) * v3
      + (-7710336 - 9937920 * (m : ℤ) - 5336152 * (m : ℤ) ^ 2 - 1550064 * (m : ℤ) ^ 3 - 263456 * (m : ℤ) ^ 4 - 26224 * (m : ℤ) ^ 5 - 1416 * (m : ℤ) ^ 6 - 32 * (m : ℤ) ^ 7) * r3_2
      + (1555200 + 2229120 * (m : ℤ) + 1342896 * (m : ℤ) ^ 2 + 441056 * (m : ℤ) ^ 3 + 85360 * (m : ℤ) ^ 4 + 9744 * (m : ℤ) ^ 5 + 608 * (m : ℤ) ^ 6 + 16 * (m : ℤ) ^ 7) * r3_3
      + (-207360 - 271872 * (m : ℤ) - 145440 * (m : ℤ) ^ 2 - 40592 * (m : ℤ) ^ 3 - 6224 * (m : ℤ) ^ 4 - 496 * (m : ℤ) ^ 5 - 16 * (m : ℤ) ^ 6) * r3_4
      + (362880 + 527616 * (m : ℤ) + 322488 * (m : ℤ) ^ 2 + 107396 * (m : ℤ) ^ 3 + 21040 * (m : ℤ) ^ 4 + 2424 * (m : ℤ) ^ 5 + 152 * (m : ℤ) ^ 6 + 4 * (m : ℤ) ^ 7) * r3_5
      + (2903040 + 4583808 * (m : ℤ) + 3107520 * (m : ℤ) ^ 2 + 1181656 * (m : ℤ) ^ 3 + 275716 * (m : ℤ) ^ 4 + 40432 * (m : ℤ) ^ 5 + 3640 * (m : ℤ) ^ 6 + 184 * (m : ℤ) ^ 7 + 4 * (m : ℤ) ^ 8) * z3_1
      + (21496320 + 32057664 * (m : ℤ) + 20428400 * (m : ℤ) ^ 2 + 7266384 * (m : ℤ) ^ 3 + 1577808 * (m : ℤ) ^ 4 + 214080 * (m : ℤ) ^ 5 + 17712 * (m : ℤ) ^ 6 + 816 * (m : ℤ) ^ 7 + 16 * (m : ℤ) ^ 8) * u4
      + (-35233920 - 52462464 * (m : ℤ) - 33515576 * (m : ℤ) ^ 2 - 12018328 * (m : ℤ) ^ 3 - 2649808 * (m : ℤ) ^ 4 - 368368 * (m : ℤ) ^ 5 - 31576 * (m : ℤ) ^ 6 - 1528 * (m : ℤ) ^ 7 - 32 * (m : ℤ) ^ 8) * v4
      + (3054240 + 3837048 * (m : ℤ) + 1992500 * (m : ℤ) ^ 2 + 554192 * (m : ℤ) ^ 3 + 89048 * (m : ℤ) ^ 4 + 8240 * (m : ℤ) ^ 5 + 404 * (m : ℤ) ^ 6 + 8 * (m : ℤ) ^ 7) * r4_2
      + (-3483360 - 4619592 * (m : ℤ) - 2563364 * (m : ℤ) ^ 2 - 773216 * (m : ℤ) ^ 3 - 137252 * (m : ℤ) ^ 4 - 14372 * (m : ℤ) ^ 5 - 824 * (m : ℤ) ^ 6 - 20 * (m : ℤ) ^ 7) * r4_3
      + (413280 + 502056 * (m : ℤ) + 247780 * (m : ℤ) ^ 2 + 63680 * (m : ℤ) ^ 3 + 9000 * (m : ℤ) ^ 4 + 664 * (m : ℤ) ^ 5 + 20 * (m : ℤ) ^ 6) * r4_4
      + (-826560 - 1107432 * (m : ℤ) - 621074 * (m : ℤ) ^ 2 - 189305 * (m : ℤ) ^ 3 - 33920 * (m : ℤ) ^ 4 - 3578 * (m : ℤ) ^ 5 - 206 * (m : ℤ) ^ 6 - 5 * (m : ℤ) ^ 7) * r4_5
      + (-7439040 - 10793448 * (m : ℤ) - 6697098 * (m : ℤ) ^ 2 - 2324819 * (m : ℤ) ^ 3 - 494585 * (m : ℤ) ^ 4 - 66122 * (m : ℤ) ^ 5 - 5432 * (m : ℤ) ^ 6 - 251 * (m : ℤ) ^ 7 - 5 * (m : ℤ) ^ 8) * z4_1
      + (-1252800 - 1764720 * (m : ℤ) - 1046352 * (m : ℤ) ^ 2 - 338964 * (m : ℤ) ^ 3 - 64872 * (m : ℤ) ^ 4 - 7344 * (m : ℤ) ^ 5 - 456 * (m : ℤ) ^ 6 - 12 * (m : ℤ) ^ 7) * u5
      + (10532160 + 15419952 * (m : ℤ) + 9667704 * (m : ℤ) ^ 2 + 3396080 * (m : ℤ) ^ 3 + 732296 * (m : ℤ) ^ 4 + 99416 * (m : ℤ) ^ 5 + 8312 * (m : ℤ) ^ 6 + 392 * (m : ℤ) ^ 7 + 8 * (m : ℤ) ^ 8) * v5
      + (-250560 - 302832 * (m : ℤ) - 148704 * (m : ℤ) ^ 2 - 38052 * (m : ℤ) ^ 3 - 5364 * (m : ℤ) ^ 4 - 396 * (m : ℤ) ^ 5 - 12 * (m : ℤ) ^ 6) * r5_2
      + (756000 + 997560 * (m : ℤ) + 549852 * (m : ℤ) ^ 2 + 164416 * (m : ℤ) ^ 3 + 28860 * (m : ℤ) ^ 4 + 2980 * (m : ℤ) ^ 5 + 168 * (m : ℤ) ^ 6 + 4 * (m : ℤ) ^ 7) * r5_3
      + (-80640 - 98208 * (m : ℤ) - 48616 * (m : ℤ) ^ 2 - 12540 * (m : ℤ) ^ 3 - 1780 * (m : ℤ) ^ 4 - 132 * (m : ℤ) ^ 5 - 4 * (m : ℤ) ^ 6) * r5_4
      + (181440 + 241128 * (m : ℤ) + 133938 * (m : ℤ) ^ 2 + 40369 * (m : ℤ) ^ 3 + 7140 * (m : ℤ) ^ 4 + 742 * (m : ℤ) ^ 5 + 42 * (m : ℤ) ^ 6 + (m : ℤ) ^ 7) * r5_5
      + (1814400 + 2592720 * (m : ℤ) + 1580508 * (m : ℤ) ^ 2 + 537628 * (m : ℤ) ^ 3 + 111769 * (m : ℤ) ^ 4 + 14560 * (m : ℤ) ^ 5 + 1162 * (m : ℤ) ^ 6 + 52 * (m : ℤ) ^ 7 + (m : ℤ) ^ 8) * z5_1
