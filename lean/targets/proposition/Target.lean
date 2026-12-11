import Mathlib

-- note.tex, Sections 1 and 4. Two terminals and the interior vertices of three paths.
abbrev ThetaVertex (lengths : Fin 3 → ℕ) :=
  Fin 2 ⊕ (Σ i : Fin 3, Fin (lengths i - 1))

-- note.tex, Section 4. Adjacency consists precisely of the edges along the three paths.
def thetaGraph (lengths : Fin 3 → ℕ) : SimpleGraph (ThetaVertex lengths) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | .inl u, .inl v => u = 0 ∧ v = 1 ∧ ∃ i, lengths i = 1
    | .inl u, .inr ⟨_, j⟩ => u = 0 ∧ j.val = 0
    | .inr ⟨i, j⟩, .inl v => v = 1 ∧ j.val + 1 = lengths i - 1
    | .inr ⟨i, j⟩, .inr ⟨i', j'⟩ => i = i' ∧ j.val + 1 = j'.val

-- note.tex, Section 4. The three path lengths in order.
abbrev thetaLengths (a b c : ℕ) : Fin 3 → ℕ :=
  ![a, b, c]

-- note.tex, Sections 1 and 3. M_e = D - e A.
noncomputable def spectralMatrix {V : Type} [Fintype V]
    (G : SimpleGraph V) (e : ℝ) : Matrix V V ℝ := by
  classical
  exact G.degMatrix ℝ - e • G.adjMatrix ℝ

-- note.tex, Section 3. Algebraic eigenvalue multiplicity for the real symmetric matrices.
noncomputable def eigenMultiplicity {V : Type} [Fintype V]
    (G : SimpleGraph V) (e eigenvalue : ℝ) : ℕ := by
  classical
  exact (spectralMatrix G e).charpoly.rootMultiplicity eigenvalue

-- note.tex, Section 1. The largest eigenvalue multiplicity.
noncomputable def maxMultiplicity {V : Type} [Fintype V]
    (G : SimpleGraph V) (e : ℝ) : ℕ :=
  sSup (Set.range (eigenMultiplicity G e))

-- note.tex, Section 1. The minimum size of a set of vertices that distinguishes distance profiles.
noncomputable def metricDimension {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧
    ∀ u v : V, u ≠ v → ∃ w ∈ S, G.dist u w ≠ G.dist v w}

-- note.tex, Theorem ar:thm:complete. The list contributed by three singular paths.
def commonDoubles (d : ℕ) (e : ℝ) : Set ℝ :=
  {x | ∃ j : ℕ, 1 ≤ j ∧ j ≤ (d - 1) / 2 ∧
    x = 2 - 2 * e * Real.cos (2 * Real.pi * (j : ℝ) / (d : ℝ))}

-- note.tex, Theorem ar:thm:complete. The list contributed by a pair of singular paths.
def pairDoubles (r s m : ℕ) (e : ℝ) : Set ℝ :=
  let g := Nat.gcd (Nat.gcd r s) (m - 1)
  let u := r / g
  let v := s / g
  let w := (m - 1) / g
  {x | ∃ k : ℕ, 1 ≤ k ∧ k < g ∧ k * u % 2 = k * v % 2 ∧
    e = (if k * w % 2 = k * u % 2 then 1 else -1) ∧
    x = 2 - 2 * e * Real.cos ((k : ℝ) * Real.pi / (g : ℝ))}

-- note.tex, Theorem ar:thm:complete. The two formulas n_+ and n_- for a pair's count.
noncomputable def pairCount (r s m : ℕ) (e : ℝ) : ℕ := by
  classical
  let g := Nat.gcd (Nat.gcd r s) (m - 1)
  let u := r / g
  let v := s / g
  let w := (m - 1) / g
  exact if e = 1 then (g - 1) / 2 +
      (if u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1 then g / 2 else 0)
    else if u % 2 = v % 2 ∧ u % 2 ≠ w % 2 then g / 2 else 0

def wishpool_target_prop : Prop :=
  ∀ a b c : ℕ, 2 ≤ a → a < b → b < c →
    (a % 2 ≠ b % 2 ∨ a % 2 ≠ c % 2) →
    let d := Nat.gcd (Nat.gcd a b) c
    let G := thetaGraph (thetaLengths a b c)
    d % 2 = 1 ∧ metricDimension G = 2 ∧
    (∀ e : ℝ, (e = 1 ∨ e = -1) →
      let lists : Fin 4 → Set ℝ :=
        ![commonDoubles d e, pairDoubles a b c e, pairDoubles a c b e, pairDoubles b c a e]
      let N := (d - 1) / 2 + pairCount a b c e + pairCount a c b e + pairCount b c a e
      (∀ i j : Fin 4, i ≠ j → Disjoint (lists i) (lists j)) ∧
      (∀ x : ℝ,
        ((∃ i, x ∈ lists i) → eigenMultiplicity G e x = 2) ∧
        ((∀ i, x ∉ lists i) → eigenMultiplicity G e x ≤ 1)) ∧
      (lists 0).encard = ((d - 1) / 2 : ℕ) ∧
      (lists 1).encard = (pairCount a b c e : ENat) ∧
      (lists 2).encard = (pairCount a c b e : ENat) ∧
      (lists 3).encard = (pairCount b c a e : ENat) ∧
      ({x : ℝ | eigenMultiplicity G e x = 2} : Set ℝ).encard = (N : ENat) ∧
      maxMultiplicity G e = (if 0 < N then 2 else 1) ∧
      (maxMultiplicity G e = metricDimension G ↔ 0 < N))
