import Target
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-!
The fan of triangles at `p 0`, listed in the order of the vertices, is a triangulation with a path
as dual graph. A supporting line at the midpoint of each side shows that the region lies on one
side of every side. Plücker's identity for determinants then gives the angular order of the
vertices around `p 0`.
-/

/-- The determinant of two plane vectors, scaled by `s`. -/
def crossBFEE (s : ℝ) (u v : Point29) : ℝ := s * (u.1 * v.2 - u.2 * v.1)

theorem cross_plucker (s : ℝ) (a b c d : Point29) :
    crossBFEE s a c * crossBFEE s b d =
      crossBFEE s a b * crossBFEE s c d + crossBFEE s a d * crossBFEE s b c := by
  unfold crossBFEE; ring

theorem cross_ne_zero_swap {s : ℝ} {u v : Point29} (h : crossBFEE s u v ≠ 0) :
    u.1 * v.2 - u.2 * v.1 ≠ 0 := fun h0 => h (by unfold crossBFEE; rw [h0, mul_zero])

/-- Membership in a nondegenerate triangle with corner `o`. -/
theorem mem_triangle {s : ℝ} {o a b : Point29} (h : 0 < crossBFEE s (a - o) (b - o))
    (x : Point29) :
    x ∈ convexHull ℝ ({o, a, b} : Set Point29) ↔
      0 ≤ crossBFEE s (a - o) (x - o) ∧ 0 ≤ crossBFEE s (x - o) (b - o) ∧
        crossBFEE s (a - o) (x - o) + crossBFEE s (x - o) (b - o) ≤
          crossBFEE s (a - o) (b - o) := by
  constructor
  · intro hx
    have hconv : Convex ℝ {x : Point29 | 0 ≤ crossBFEE s (a - o) (x - o) ∧
        0 ≤ crossBFEE s (x - o) (b - o) ∧
        crossBFEE s (a - o) (x - o) + crossBFEE s (x - o) (b - o) ≤
          crossBFEE s (a - o) (b - o)} := by
      intro y hy z hz t r ht hr htr
      obtain rfl : t = 1 - r := by linarith
      obtain ⟨y1, y2, y3⟩ := hy
      obtain ⟨z1, z2, z3⟩ := hz
      have e1 : crossBFEE s (a - o) ((1 - r) • y + r • z - o) =
          (1 - r) * crossBFEE s (a - o) (y - o) + r * crossBFEE s (a - o) (z - o) := by
        simp only [crossBFEE, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have e2 : crossBFEE s ((1 - r) • y + r • z - o) (b - o) =
          (1 - r) * crossBFEE s (y - o) (b - o) + r * crossBFEE s (z - o) (b - o) := by
        simp only [crossBFEE, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e1]; positivity
      · rw [e2]; positivity
      · rw [e1, e2]
        nlinarith [mul_le_mul_of_nonneg_left y3 ht, mul_le_mul_of_nonneg_left z3 hr]
    have hsub : ({o, a, b} : Set Point29) ⊆ {x : Point29 | 0 ≤ crossBFEE s (a - o) (x - o) ∧
        0 ≤ crossBFEE s (x - o) (b - o) ∧
        crossBFEE s (a - o) (x - o) + crossBFEE s (x - o) (b - o) ≤
          crossBFEE s (a - o) (b - o)} := by
      have z1 : ∀ u : Point29, crossBFEE s u u = 0 := fun u => by unfold crossBFEE; ring
      have z2 : ∀ u : Point29, crossBFEE s u 0 = 0 := fun u => by simp [crossBFEE]
      have z3 : ∀ u : Point29, crossBFEE s 0 u = 0 := fun u => by simp [crossBFEE]
      rintro y (rfl | rfl | rfl)
      · simp only [Set.mem_ofPred_eq, sub_self, z2, z3]
        exact ⟨le_rfl, le_rfl, by linarith⟩
      · simp only [Set.mem_ofPred_eq, z1]
        exact ⟨le_rfl, h.le, by linarith⟩
      · simp only [Set.mem_ofPred_eq, z1]
        exact ⟨h.le, le_rfl, by linarith⟩
    exact convexHull_min hsub hconv hx
  · rintro ⟨h1, h2, h3⟩
    set D := crossBFEE s (a - o) (b - o) with hD
    set A := crossBFEE s (x - o) (b - o) with hA
    set B := crossBFEE s (a - o) (x - o) with hB
    have hx : x = (1 - A / D - B / D) • o + (A / D) • a + (B / D) • b := by
      have hD0 : D ≠ 0 := h.ne'
      have k1 : D * (x.1 - o.1) = A * (a.1 - o.1) + B * (b.1 - o.1) := by
        simp only [hD, hA, hB, crossBFEE, Prod.fst_sub, Prod.snd_sub]; ring
      have k2 : D * (x.2 - o.2) = A * (a.2 - o.2) + B * (b.2 - o.2) := by
        simp only [hD, hA, hB, crossBFEE, Prod.fst_sub, Prod.snd_sub]; ring
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        linear_combination k1
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        linear_combination k2
    rw [hx]
    have hs : 0 ≤ 1 - A / D - B / D := by
      have : A / D + B / D ≤ 1 := by rw [← add_div, div_le_one h]; linarith
      linarith
    have mem : ∀ y ∈ ({o, a, b} : Set Point29), y ∈ convexHull ℝ ({o, a, b} : Set Point29) :=
      fun y hy => subset_convexHull ℝ _ hy
    have key := (convex_convexHull ℝ ({o, a, b} : Set Point29)).sum_mem
      (t := Finset.univ) (w := ![1 - A / D - B / D, A / D, B / D]) (z := ![o, a, b])
      (by
        intro i _
        fin_cases i
        · exact hs
        · exact div_nonneg h2 h.le
        · exact div_nonneg h1 h.le)
      (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring)
      (by
        intro i _
        fin_cases i
        · exact mem _ (by simp)
        · exact mem _ (by simp)
        · exact mem _ (by simp))
    simpa [Fin.sum_univ_three] using key

/-- The region lies on one side of the line through two of its points whose midpoint is not an
interior point. -/
theorem side_sign {R : Set Point29} (hR : Convex ℝ R) (hne : (interior R).Nonempty)
    {a b : Point29} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b)
    (hm : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∉ interior R) :
    ∃ l : ℝ, l ≠ 0 ∧ ∀ x ∈ R, 0 ≤ crossBFEE l (b - a) (x - a) := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hR.interior isOpen_interior hm
  set m := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b with hmdef
  have hle : ∀ x ∈ R, f x ≤ f m := by
    intro x hx
    have hx' : x ∈ closure (interior R) := by
      rw [hR.closure_interior_eq_closure_of_nonempty_interior hne]
      exact subset_closure hx
    have hcl : IsClosed {y : Point29 | f y ≤ f m} := isClosed_le f.continuous continuous_const
    exact closure_minimal (fun y hy => (hf y hy).le) hcl hx'
  have hform : ∀ x : Point29, f x = f (1, 0) * x.1 + f (0, 1) * x.2 := by
    intro x
    have : x = x.1 • ((1, 0) : Point29) + x.2 • ((0, 1) : Point29) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  set A := f (1, 0)
  set B := f (0, 1)
  have hfm : f m = (f a + f b) / 2 := by
    rw [hmdef, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have h1 := hle a ha
  have h2 := hle b hb
  have hfa : f a = f m := by linarith
  have hfb : f b = f a := by linarith
  have hd : A * (b.1 - a.1) + B * (b.2 - a.2) = 0 := by
    rw [hform a, hform b] at hfb; linarith
  have hAB : 0 < A ^ 2 + B ^ 2 := by
    obtain ⟨y, hy⟩ := hne
    have hlt := hf y hy
    by_contra hcon
    have hA0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB0 : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    rw [hform y, hform m, hA0, hB0] at hlt
    simp at hlt
  have hdd : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    by_contra hcon
    apply hab
    have e1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have e2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    ext <;> linarith
  refine ⟨A * (b.2 - a.2) - B * (b.1 - a.1), ?_, ?_⟩
  · intro hl
    have : (A ^ 2 + B ^ 2) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) = 0 := by
      linear_combination (A * (b.2 - a.2) - B * (b.1 - a.1)) * hl +
        (A * (b.1 - a.1) + B * (b.2 - a.2)) * hd
    exact (mul_pos hAB hdd).ne' this
  · intro x hx
    have hxa : A * (x.1 - a.1) + B * (x.2 - a.2) ≤ 0 := by
      have := hle x hx
      rw [← hfa, hform x, hform a] at this
      linarith
    have e : crossBFEE (A * (b.2 - a.2) - B * (b.1 - a.1)) (b - a) (x - a) =
        ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * (-(A * (x.1 - a.1) + B * (x.2 - a.2))) := by
      simp only [crossBFEE, Prod.fst_sub, Prod.snd_sub]
      linear_combination ((b.1 - a.1) * (x.1 - a.1) + (b.2 - a.2) * (x.2 - a.2)) * hd
    rw [e]
    exact mul_nonneg hdd.le (by linarith)

/-- Three collinear points: one of them lies on the segment between the others. -/
theorem segment_of_det_zero {a b c : Point29} (hab : a ≠ b)
    (h : (b - a).1 * (c - a).2 - (b - a).2 * (c - a).1 = 0) :
    b ∈ segment ℝ a c ∨ c ∈ segment ℝ b a ∨ a ∈ segment ℝ c b := by
  have hdd : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    by_contra hcon
    apply hab
    have e1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have e2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    ext <;> linarith
  simp only [Prod.fst_sub, Prod.snd_sub] at h
  have hcol : Collinear ℝ ({a, b, c} : Set Point29) := by
    rw [collinear_iff_of_mem (p₀ := a) (by simp)]
    refine ⟨b - a, ?_⟩
    rintro y (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨((y.1 - a.1) * (b.1 - a.1) + (y.2 - a.2) * (b.2 - a.2)) /
        ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2), ?_⟩
      ext
      · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        field_simp
        linear_combination (-(b.2 - a.2)) * h
      · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        field_simp
        linear_combination (b.1 - a.1) * h
  rcases hcol.wbtw_or_wbtw_or_wbtw with h1 | h1 | h1
  · exact Or.inl (mem_segment_iff_wbtw.mpr h1)
  · exact Or.inr (Or.inl (mem_segment_iff_wbtw.mpr h1))
  · exact Or.inr (Or.inr (mem_segment_iff_wbtw.mpr h1))

/-- Three corners of the polygon are never collinear. -/
theorem corner_det_ne {n : ℕ} {p : ℕ → Point29}
    (hinj : ∀ i < n, ∀ j < n, p i = p j → i = j)
    (hext : ∀ i < n, p i ∉ convexHull ℝ {x | ∃ j < n, j ≠ i ∧ x = p j})
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : (p j - p i).1 * (p k - p i).2 - (p j - p i).2 * (p k - p i).1 ≠ 0 := by
  intro h
  have hpij : p i ≠ p j := fun e => hij (hinj i hi j hj e)
  have hsub : ∀ a b c : ℕ, a < n → b < n → c < n → a ≠ c → b ≠ c → p c ∈ segment ℝ (p a) (p b) →
      False := by
    intro a b c ha hb hc hac hbc hmem
    exact hext c hc (segment_subset_convexHull (s := {x | ∃ j < n, j ≠ c ∧ x = p j})
      ⟨a, ha, hac, rfl⟩ ⟨b, hb, hbc, rfl⟩ hmem)
  rcases segment_of_det_zero hpij h with h1 | h1 | h1
  · exact hsub i k j hi hk hj hij hjk.symm h1
  · exact hsub j i k hj hi hk hjk hik h1
  · exact hsub k j i hk hj hi hik.symm hij.symm h1

/-- All sides have the same orientation with respect to the region. -/
theorem common_orientation {n : ℕ} {p : ℕ → Point29} {R : Set Point29} (hpoly : polygon29 n p R)
    (hR : Convex ℝ R) (hext : ∀ i < n, p i ∉ convexHull ℝ {x | ∃ j < n, j ≠ i ∧ x = p j}) :
    (∀ i < n, p i ∈ R) ∧ ∃ s : ℝ, s ≠ 0 ∧ ∀ i < n, ∀ x ∈ R,
      0 ≤ crossBFEE s (p ((i + 1) % n) - p i) (x - p i) := by
  obtain ⟨hn, hinj, -, hcomp, hne, hfr⟩ := hpoly
  have hside : ∀ i < n, convexHull ℝ (side29 n p i) ⊆ frontier R :=
    fun i hi x hx => (hfr x).mpr ⟨i, hi, hx⟩
  have hpR : ∀ i < n, p i ∈ R := by
    intro i hi
    have h1 : p i ∈ frontier R := hside i hi (subset_convexHull ℝ _ (by simp [side29]))
    exact hcomp.isClosed.frontier_subset h1
  refine ⟨hpR, ?_⟩
  have hmod : ∀ i, (i + 1) % n < n := fun i => Nat.mod_lt _ (by omega)
  have hmodne : ∀ i < n, i ≠ (i + 1) % n := by
    intro i hi
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · have : i + 1 = n := by omega
      rw [this, Nat.mod_self]; omega
  have hsgn : ∀ i < n, ∃ l : ℝ, l ≠ 0 ∧ ∀ x ∈ R,
      0 ≤ crossBFEE l (p ((i + 1) % n) - p i) (x - p i) := by
    intro i hi
    refine side_sign hR hne (hpR i hi) (hpR _ (hmod i))
      (fun e => hmodne i hi (hinj i hi _ (hmod i) e)) ?_
    have h1 : (1 / 2 : ℝ) • p i + (1 / 2 : ℝ) • p ((i + 1) % n) ∈ frontier R := by
      apply hside i hi
      exact (convex_convexHull ℝ (side29 n p i))
        (subset_convexHull ℝ _ (by simp [side29])) (subset_convexHull ℝ _ (by simp [side29]))
        (by norm_num) (by norm_num) (by norm_num)
    exact fun h2 => h1.2 h2
  obtain ⟨s, hs0, hs⟩ := hsgn 0 (by omega)
  refine ⟨s, hs0, ?_⟩
  intro i
  induction i with
  | zero => intro _; exact hs
  | succ i ih =>
    intro hi
    have hi' : i < n := by omega
    have IH := ih hi'
    obtain ⟨l, hl0, hl⟩ := hsgn (i + 1) hi
    have e1 : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt hi
    rw [e1] at IH
    set k := (i + 1 + 1) % n with hk
    have hkn : k < n := hmod (i + 1)
    have hk1 : k ≠ i + 1 := (hmodne (i + 1) hi).symm
    have hk0 : k ≠ i := by
      rcases Nat.lt_or_ge (i + 1 + 1) n with h | h
      · rw [hk, Nat.mod_eq_of_lt h]; omega
      · have : i + 1 + 1 = n := by omega
        rw [hk, this, Nat.mod_self]; omega
    set d := (p (i + 1) - p i).1 * (p k - p i).2 - (p (i + 1) - p i).2 * (p k - p i).1 with hd
    have hd0 : d ≠ 0 :=
      corner_det_ne hinj hext hi' hi hkn (by omega) (fun e => hk0 e.symm) (fun e => hk1 e.symm)
    have p1 : 0 < s * d := lt_of_le_of_ne (IH (p k) (hpR k hkn)) (mul_ne_zero hs0 hd0).symm
    have p2 : 0 ≤ l * d := by
      have := hl (p i) (hpR i hi')
      have e : crossBFEE l (p k - p (i + 1)) (p i - p (i + 1)) = l * d := by
        simp only [hd, crossBFEE, Prod.fst_sub, Prod.snd_sub]; ring
      rwa [e] at this
    have p3 : 0 < l * d := lt_of_le_of_ne p2 (mul_ne_zero hl0 hd0).symm
    have p4 : 0 < l * s := by
      have : 0 < (l * s) * d ^ 2 := by nlinarith [mul_pos p1 p3]
      exact pos_of_mul_pos_left this (sq_nonneg d)
    intro x hx
    have p5 := hl x hx
    unfold crossBFEE at p5 ⊢
    set t := (p k - p (i + 1)).1 * (x - p (i + 1)).2 - (p k - p (i + 1)).2 * (x - p (i + 1)).1
    have p6 : 0 ≤ (l * s) * (s * t) := by
      have : (l * s) * (s * t) = s ^ 2 * (l * t) := by ring
      rw [this]; exact mul_nonneg (sq_nonneg s) p5
    exact nonneg_of_mul_nonneg_right p6 p4

/-- The fan triangle with corners `p 0`, `p (k + 1)` and `p (k + 2)`. -/
def fanBFEE (p : ℕ → Point29) (k : ℕ) : Set Point29 := {p 0, p (k + 1), p (k + 2)}

/-- The angular order of the corners around `p 0`, and the cone conditions on the region. -/
theorem fan_facts {n : ℕ} {p : ℕ → Point29} {R : Set Point29} (hpoly : polygon29 n p R)
    (hR : Convex ℝ R) (hext : ∀ i < n, p i ∉ convexHull ℝ {x | ∃ j < n, j ≠ i ∧ x = p j}) :
    ∃ s : ℝ, (∀ j < n, ∀ i, 1 ≤ i → i < j → 0 < crossBFEE s (p i - p 0) (p j - p 0)) ∧
      ∀ x ∈ R, 0 ≤ crossBFEE s (p 1 - p 0) (x - p 0) ∧
        0 ≤ crossBFEE s (x - p 0) (p (n - 1) - p 0) ∧
        ∀ i, 1 ≤ i → i + 1 < n →
          crossBFEE s (p i - p 0) (x - p 0) + crossBFEE s (x - p 0) (p (i + 1) - p 0) ≤
            crossBFEE s (p i - p 0) (p (i + 1) - p 0) := by
  obtain ⟨hpR, s, hs0, hs⟩ := common_orientation hpoly hR hext
  obtain ⟨hn, hinj, -, -, -, -⟩ := hpoly
  have first : ∀ j < n, 1 < j → 0 < crossBFEE s (p 1 - p 0) (p j - p 0) := by
    intro j hj h1
    have h := hs 0 (by omega) (p j) (hpR j hj)
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < n)] at h
    exact lt_of_le_of_ne h (mul_ne_zero hs0 (corner_det_ne hinj hext (by omega) (by omega) hj
      (by omega) (by omega) (by omega))).symm
  have next : ∀ i, 1 ≤ i → i + 1 < n → 0 < crossBFEE s (p i - p 0) (p (i + 1) - p 0) := by
    intro i hi1 hi
    have h := hs i (by omega) (p 0) (hpR 0 (by omega))
    rw [Nat.mod_eq_of_lt hi] at h
    have e : crossBFEE s (p (i + 1) - p i) (p 0 - p i) =
        crossBFEE s (p i - p 0) (p (i + 1) - p 0) := by
      simp only [crossBFEE, Prod.fst_sub, Prod.snd_sub]; ring
    rw [e] at h
    exact lt_of_le_of_ne h (mul_ne_zero hs0 (corner_det_ne hinj hext (by omega) (by omega) hi
      (by omega) (by omega) (by omega))).symm
  refine ⟨s, ?_, ?_⟩
  · intro j
    induction j with
    | zero => intro _ i _ h; omega
    | succ j ih =>
      intro hj i hi1 hij
      rcases Nat.lt_or_ge i j with h | h
      · have a1 := ih (by omega) i hi1 h
        rcases Nat.lt_or_ge 1 i with h1 | h1
        · have pl := cross_plucker s (p 1 - p 0) (p i - p 0) (p j - p 0) (p (j + 1) - p 0)
          have b1 := first i (by omega) h1
          have b2 := first j (by omega) (by omega)
          have b3 := first (j + 1) hj (by omega)
          have b4 := next j (by omega) hj
          have : 0 < crossBFEE s (p 1 - p 0) (p j - p 0) *
              crossBFEE s (p i - p 0) (p (j + 1) - p 0) := by
            rw [pl]; exact add_pos (mul_pos b1 b4) (mul_pos b3 a1)
          exact pos_of_mul_pos_right this b2.le
        · obtain rfl : i = 1 := by omega
          exact first (j + 1) hj (by omega)
      · obtain rfl : i = j := by omega
        exact next i hi1 hj
  · intro x hx
    refine ⟨?_, ?_, ?_⟩
    · have h := hs 0 (by omega) x hx
      rwa [Nat.mod_eq_of_lt (by omega : 0 + 1 < n)] at h
    · have h := hs (n - 1) (by omega) x hx
      rw [show (n - 1 + 1) % n = 0 by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]] at h
      have e : crossBFEE s (p 0 - p (n - 1)) (x - p (n - 1)) =
          crossBFEE s (x - p 0) (p (n - 1) - p 0) := by
        simp only [crossBFEE, Prod.fst_sub, Prod.snd_sub]; ring
      rwa [e] at h
    · intro i hi1 hi
      have h := hs i (by omega) x hx
      rw [Nat.mod_eq_of_lt hi] at h
      have e : crossBFEE s (p (i + 1) - p i) (x - p i) =
          crossBFEE s (p i - p 0) (p (i + 1) - p 0) -
            (crossBFEE s (p i - p 0) (x - p 0) + crossBFEE s (x - p 0) (p (i + 1) - p 0)) := by
        simp only [crossBFEE, Prod.fst_sub, Prod.snd_sub]; ring
      rw [e] at h
      linarith

/-- Two fan triangles meet exactly in the hull of their common corners. -/
theorem fan_inter {n : ℕ} {p : ℕ → Point29} {s : ℝ}
    (hord : ∀ j < n, ∀ i, 1 ≤ i → i < j → 0 < crossBFEE s (p i - p 0) (p j - p 0))
    {k l : ℕ} (hkl : k < l) (hl : l + 2 < n) :
    convexHull ℝ (fanBFEE p k) ∩ convexHull ℝ (fanBFEE p l) =
      convexHull ℝ (fanBFEE p k ∩ fanBFEE p l) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxk, hxl⟩
    have hk0 := hord (k + 2) (by omega) (k + 1) (by omega) (by omega)
    have hl0 := hord (l + 2) (by omega) (l + 1) (by omega) (by omega)
    obtain ⟨a1, a2, a3⟩ := (mem_triangle hk0 x).mp hxk
    obtain ⟨b1, b2, b3⟩ := (mem_triangle hl0 x).mp hxl
    have anti : ∀ u v : Point29, crossBFEE s u v = -crossBFEE s v u := fun u v => by
      unfold crossBFEE; ring
    -- the coordinate of `x` along the first edge of the triangle `k` vanishes
    have pl := cross_plucker s (p (k + 1) - p 0) (p (k + 2) - p 0) (x - p 0) (p (l + 1) - p 0)
    have c1 := hord (l + 1) (by omega) (k + 1) (by omega) (by omega)
    rcases Nat.lt_or_ge (k + 1) l with h | h
    · -- the triangles share only the corner `p 0`
      have c2 := hord (l + 1) (by omega) (k + 2) (by omega) (by omega)
      have d1 := anti (x - p 0) (p (l + 1) - p 0)
      have d2 := anti (p (k + 2) - p 0) (x - p 0)
      rw [d1, d2] at pl
      have e1 : crossBFEE s (p (k + 1) - p 0) (x - p 0) = 0 := by
        nlinarith [mul_nonneg a1 c2.le, mul_nonneg hk0.le b1, mul_nonneg c1.le a2,
          mul_pos hk0 c2]
      have e2 : crossBFEE s (x - p 0) (p (k + 2) - p 0) = 0 := by
        rw [e1] at pl
        nlinarith [mul_nonneg hk0.le b1, mul_nonneg c1.le a2]
      have hx0 : x = p 0 := by
        have k1 : crossBFEE s (p (k + 1) - p 0) (p (k + 2) - p 0) * (x.1 - (p 0).1) =
            crossBFEE s (x - p 0) (p (k + 2) - p 0) * ((p (k + 1)).1 - (p 0).1) +
            crossBFEE s (p (k + 1) - p 0) (x - p 0) * ((p (k + 2)).1 - (p 0).1) := by
          simp only [crossBFEE, Prod.fst_sub, Prod.snd_sub]; ring
        have k2 : crossBFEE s (p (k + 1) - p 0) (p (k + 2) - p 0) * (x.2 - (p 0).2) =
            crossBFEE s (x - p 0) (p (k + 2) - p 0) * ((p (k + 1)).2 - (p 0).2) +
            crossBFEE s (p (k + 1) - p 0) (x - p 0) * ((p (k + 2)).2 - (p 0).2) := by
          simp only [crossBFEE, Prod.fst_sub, Prod.snd_sub]; ring
        rw [e1, e2, zero_mul, zero_mul, add_zero] at k1 k2
        have m1 := (mul_eq_zero.mp k1).resolve_left hk0.ne'
        have m2 := (mul_eq_zero.mp k2).resolve_left hk0.ne'
        ext <;> linarith
      rw [hx0]
      exact subset_convexHull ℝ _ ⟨by simp [fanBFEE], by simp [fanBFEE]⟩
    · -- consecutive triangles share the diagonal to `p (k + 2)`
      obtain rfl : l = k + 1 := by omega
      have e2 : crossBFEE s (x - p 0) (p (k + 2) - p 0) = 0 := by
        have := anti (p (k + 1 + 1) - p 0) (x - p 0)
        rw [this] at b1
        exact le_antisymm (by linarith) a2
      rw [e2, add_zero] at a3
      set D := crossBFEE s (p (k + 1) - p 0) (p (k + 2) - p 0) with hD
      set B := crossBFEE s (p (k + 1) - p 0) (x - p 0) with hB
      have hx : x = (1 - B / D) • p 0 + (B / D) • p (k + 2) := by
        have hD0 : D ≠ 0 := hk0.ne'
        have k1 : D * (x.1 - (p 0).1) = B * ((p (k + 2)).1 - (p 0).1) := by
          have : D * (x.1 - (p 0).1) =
              crossBFEE s (x - p 0) (p (k + 2) - p 0) * ((p (k + 1)).1 - (p 0).1) +
              B * ((p (k + 2)).1 - (p 0).1) := by
            simp only [hD, hB, crossBFEE, Prod.fst_sub, Prod.snd_sub]; ring
          rw [this, e2]; ring
        have k2 : D * (x.2 - (p 0).2) = B * ((p (k + 2)).2 - (p 0).2) := by
          have : D * (x.2 - (p 0).2) =
              crossBFEE s (x - p 0) (p (k + 2) - p 0) * ((p (k + 1)).2 - (p 0).2) +
              B * ((p (k + 2)).2 - (p 0).2) := by
            simp only [hD, hB, crossBFEE, Prod.fst_sub, Prod.snd_sub]; ring
          rw [this, e2]; ring
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          field_simp
          linear_combination k1
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          field_simp
          linear_combination k2
      rw [hx]
      have m1 : p 0 ∈ fanBFEE p k ∩ fanBFEE p (k + 1) :=
        ⟨by simp [fanBFEE], by simp [fanBFEE]⟩
      have m2 : p (k + 2) ∈ fanBFEE p k ∩ fanBFEE p (k + 1) :=
        ⟨by simp [fanBFEE], by simp [fanBFEE]⟩
      exact (convex_convexHull ℝ (fanBFEE p k ∩ fanBFEE p (k + 1)))
        (subset_convexHull ℝ _ m1) (subset_convexHull ℝ _ m2)
        (sub_nonneg.mpr ((div_le_one hk0).mpr a3)) (div_nonneg a1 hk0.le) (by ring)
  · exact Set.subset_inter (convexHull_mono Set.inter_subset_left)
      (convexHull_mono Set.inter_subset_right)

theorem wishpool_solution : wishpool_target_prop := by
  intro n p R hpoly hR hext
  obtain ⟨s, hord, hcone⟩ := fan_facts hpoly hR hext
  have hpR := (common_orientation hpoly hR hext).1
  obtain ⟨hn, hinj, -, -, -, -⟩ := hpoly
  have hne : ∀ i < n, ∀ j < n, i ≠ j → p i ≠ p j := fun i hi j hj h e => h (hinj i hi j hj e)
  have hfne : ∀ k l, k < l → l + 2 < n → fanBFEE p k ≠ fanBFEE p l := by
    intro k l hkl hl e
    have : p (l + 2) ∈ fanBFEE p k := by rw [e]; simp [fanBFEE]
    rcases this with h | h | h
    · exact hne _ (by omega) _ (by omega) (by omega) h
    · exact hne _ (by omega) _ (by omega) (by omega) h
    · exact hne _ (by omega) _ (by omega) (by omega) h
  refine ⟨n - 2, fanBFEE p, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    refine ⟨?_, ?_, ?_⟩
    · rintro x (rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨k + 1, by omega, rfl⟩
      · exact ⟨k + 2, by omega, rfl⟩
    · exact Set.ncard_eq_three.mpr ⟨p 0, p (k + 1), p (k + 2),
        hne _ (by omega) _ (by omega) (by omega), hne _ (by omega) _ (by omega) (by omega),
        hne _ (by omega) _ (by omega) (by omega), rfl⟩
    · have hdet := cross_ne_zero_swap
        (hord (k + 2) (by omega) (k + 1) (by omega) (by omega)).ne'
      have haff : AffineIndependent ℝ ![p 0, p (k + 1), p (k + 2)] := by
        rw [affineIndependent_iff_not_collinear_set]
        intro hcol
        rw [collinear_iff_of_mem (p₀ := p 0) (by simp)] at hcol
        obtain ⟨v, hv⟩ := hcol
        obtain ⟨r1, h1⟩ := hv (p (k + 1)) (by simp)
        obtain ⟨r2, h2⟩ := hv (p (k + 2)) (by simp)
        apply hdet
        rw [h1, h2]
        simp only [vadd_eq_add, add_sub_cancel_right, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have hr := haff.range
      have hset : Set.range ![p 0, p (k + 1), p (k + 2)] = fanBFEE p k := by
        ext y
        simp only [fanBFEE, Set.mem_range, Fin.exists_fin_succ, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        simp [eq_comm]
      rwa [hset] at hr
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨0, by omega, by simp [fanBFEE]⟩
    · rcases Nat.lt_or_ge (j + 1) n with h | h
      · refine ⟨j - 1, by omega, ?_⟩
        have : j - 1 + 1 = j := by omega
        simp [fanBFEE, this]
      · refine ⟨n - 3, by omega, ?_⟩
        have : n - 3 + 2 = j := by omega
        simp [fanBFEE, this]
  · intro x
    constructor
    · intro hx
      obtain ⟨c1, c2, c3⟩ := hcone x hx
      have hstep : ∀ m, m + 2 < n → (∃ k < m, 0 ≤ crossBFEE s (p (k + 1) - p 0) (x - p 0) ∧
          0 ≤ crossBFEE s (x - p 0) (p (k + 2) - p 0)) ∨
          0 ≤ crossBFEE s (p (m + 1) - p 0) (x - p 0) := by
        intro m
        induction m with
        | zero => intro _; exact Or.inr c1
        | succ m ih =>
          intro hm
          rcases ih (by omega) with ⟨k, hk, h⟩ | h
          · exact Or.inl ⟨k, by omega, h⟩
          · rcases le_or_gt 0 (crossBFEE s (p (m + 1 + 1) - p 0) (x - p 0)) with h1 | h1
            · exact Or.inr h1
            · refine Or.inl ⟨m, by omega, h, ?_⟩
              have : crossBFEE s (x - p 0) (p (m + 2) - p 0) =
                  -crossBFEE s (p (m + 1 + 1) - p 0) (x - p 0) := by
                unfold crossBFEE; ring
              rw [this]; linarith
      have hfind : ∃ k < n - 2, 0 ≤ crossBFEE s (p (k + 1) - p 0) (x - p 0) ∧
          0 ≤ crossBFEE s (x - p 0) (p (k + 2) - p 0) := by
        rcases hstep (n - 3) (by omega) with ⟨k, hk, h⟩ | h
        · exact ⟨k, by omega, h⟩
        · refine ⟨n - 3, by omega, h, ?_⟩
          have : n - 3 + 2 = n - 1 := by omega
          rw [this]; exact c2
      obtain ⟨k, hk, h1, h2⟩ := hfind
      refine ⟨k, hk, ?_⟩
      exact (mem_triangle (hord (k + 2) (by omega) (k + 1) (by omega) (by omega)) x).mpr
        ⟨h1, h2, c3 (k + 1) (by omega) (by omega)⟩
    · rintro ⟨k, hk, hx⟩
      refine convexHull_min ?_ hR hx
      rintro y (rfl | rfl | rfl)
      · exact hpR _ (by omega)
      · exact hpR _ (by omega)
      · exact hpR _ (by omega)
  · intro i hi j hj hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact ⟨hfne i j h (by omega), fan_inter hord h (by omega)⟩
    · refine ⟨(hfne j i h (by omega)).symm, ?_⟩
      rw [Set.inter_comm, Set.inter_comm (fanBFEE p i)]
      exact fan_inter hord h (by omega)
  · intro i hi
    have hset : fanBFEE p i ∩ fanBFEE p (i + 1) = {p 0, p (i + 2)} := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        rcases h1 with h | h | h
        · exact Or.inl h
        · exfalso
          rw [h] at h2
          rcases h2 with h3 | h3 | h3
          · exact hne _ (by omega) _ (by omega) (by omega) h3
          · exact hne _ (by omega) _ (by omega) (by omega) h3
          · exact hne _ (by omega) _ (by omega) (by omega) h3
        · exact Or.inr h
      · rintro (h | h)
        · exact ⟨Or.inl h, Or.inl h⟩
        · exact ⟨Or.inr (Or.inr h), Or.inr (Or.inl h)⟩
    rw [hset]
    exact Set.ncard_pair (hne _ (by omega) _ (by omega) (by omega))
