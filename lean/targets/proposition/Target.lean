import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Real.Lemmas

abbrev Point29 := ℝ × ℝ

def side29 (n : ℕ) (p : ℕ → Point29) (i : ℕ) : Set Point29 :=
  {p i, p ((i+1)%n)}

def polygon29 (n : ℕ) (p : ℕ → Point29) (R : Set Point29) : Prop :=
  3 ≤ n ∧ (∀ i < n, ∀ j < n, p i = p j → i = j) ∧
  (∀ i < n, ∀ j < n, i ≠ j →
    convexHull ℝ (side29 n p i) ∩ convexHull ℝ (side29 n p j) =
      convexHull ℝ (side29 n p i ∩ side29 n p j)) ∧
  IsCompact R ∧ (interior R).Nonempty ∧
  (∀ x, x ∈ frontier R ↔ ∃ i < n, x ∈ convexHull ℝ (side29 n p i))

def path29 (n : ℕ) (p : ℕ → Point29) (R : Set Point29) : Prop :=
  ∃ (m : ℕ) (f : ℕ → Set Point29), 0 < m ∧
    (∀ i < m, f i ⊆ {x | ∃ j < n, x = p j} ∧ (f i).ncard = 3 ∧
      AffineIndependent ℝ (fun x : f i => (x : Point29))) ∧
    (∀ j < n, ∃ i < m, p j ∈ f i) ∧
    (∀ x, x ∈ R ↔ ∃ i < m, x ∈ convexHull ℝ (f i)) ∧
    (∀ i < m, ∀ j < m, i ≠ j → f i ≠ f j ∧
      convexHull ℝ (f i) ∩ convexHull ℝ (f j) = convexHull ℝ (f i ∩ f j)) ∧
    ∀ i : ℕ, i + 1 < m → (f i ∩ f (i + 1)).ncard = 2

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p : ℕ → Point29) (R : Set Point29),
    polygon29 n p R → Convex ℝ R →
    (∀ i < n, p i ∉ convexHull ℝ {x | ∃ j < n, j ≠ i ∧ x = p j}) →
    path29 n p R
