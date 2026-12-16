import Mathlib

open Filter Topology
open scoped Classical

abbrev GKWPoint (q d : ℕ) := Fin d → Fin q

def gkwCube {q d : ℕ} (B : Set (GKWPoint q d)) (r : ℕ) : Prop :=
  ∃ (S : Finset (Fin d)) (a : GKWPoint q d),
    S.card = r ∧ B = {x | ∀ i, i ∉ S → x i = a i}

def gkwPartitions (q d : ℕ) (D : Set ℕ) (A : Set (GKWPoint q d)) :=
  {P : Set (Set (GKWPoint q d)) |
    (∀ B ∈ P, ∃ r ∈ D, gkwCube B r) ∧
    P.Pairwise Disjoint ∧ ⋃₀ P = A}

noncomputable def gkwF (q d : ℕ) (D : Set ℕ) : ℝ :=
  (gkwPartitions q d D Set.univ).ncard

noncomputable def gkwN (d : ℕ) : ℝ := (2 : ℝ)^(d-1)
noncomputable def gkwP : ℝ := Real.sqrt 3 - 1
noncomputable def gkwAlpha : ℝ := (1 - gkwP) / 2
noncomputable def gkwGamma : ℝ := -Real.log gkwP - gkwAlpha
noncomputable def gkwCount {q d : ℕ} (P : Set (Set (GKWPoint q d))) (r : ℕ) :=
  {B ∈ P | gkwCube B r}.ncard

noncomputable def gkwCovered {q d : ℕ} (P : Set (Set (GKWPoint q d))) (I : Set ℕ) :=
  {v | ∃ B ∈ P, v ∈ B ∧ ∃ r ∈ I, gkwCube B r}.ncard

noncomputable def gkwProb {q d : ℕ} (D : Set ℕ)
    (E : Set (Set (GKWPoint q d)) → Prop) : ℝ :=
  ({P ∈ gkwPartitions q d D Set.univ | E P}.ncard : ℝ) / gkwF q d D

def gkwSide {d : ℕ} (v : GKWPoint 2 d) : ℕ :=
  (∑ i, (v i).val) % 2

def gkwBalanced {d : ℕ} (A : Set (GKWPoint 2 d)) (b : ℕ) : Prop :=
  ∀ j : ℕ, j < 2 → {v ∈ A | gkwSide v = j}.ncard = b

noncomputable def gkwPsi (q x : ℝ) : ℝ :=
  Real.log (1 + q/2)/2 - x - (1-2*x)/2 * Real.log (1-2*x) - x * Real.log q

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    (∀ (A : Set (GKWPoint 2 d)) (b : ℕ), gkwBalanced A b →
      (gkwPartitions 2 d {1,2} A).ncard ≤ d^b) ∧
    ∀ t : ℕ, t ≤ 2^(d-1) →
      {P ∈ gkwPartitions 2 d {0,1,2} Set.univ |
        gkwBalanced {v | {v} ∈ P} t}.ncard ≤
      Nat.choose (2^(d-1)) t * d^(2^(d-1)-t)
