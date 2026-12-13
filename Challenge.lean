module

public import Mathlib

/-!
# A six-elevenths lower bound for Erdős problem 757

For every nonempty finite set of N real numbers with at least five distinct
positive distances on each four points, some Sidon subset has at least
(6N + 4)/11 points. In particular, the universal density is at least 6/11.
This leaves the exact constant open.

On four distinct reals the difference set consists of zero and both signs
of every positive distance. Thus a difference set of size at least eleven
expresses the five-distance condition. Sidon sums allow a repeated summand.

We also state Turcotte's I11 inequality in the sparse class. The edge family
is finite. Its labels are drawn from an infinite type with decidable equality.
Only vertices belonging to an edge count. A finite vertex set can always be
labelled in the natural numbers.

The definitions come from Amin Ouahchi's Apache-2.0 development, including
the Formal Conjectures definitions and the Open Problems Lab conventions.
See NOTICE for credits. The historical namespace refers to the source.
-/

@[expose] public section

namespace Erdos757EightFifteenths

open scoped Pointwise

/-- A Sidon set: all pairwise sums are distinct, apart from the coincidences forced by
commutativity of addition. Copied verbatim from `IsSidon` in google-deepmind/formal-conjectures,
`FormalConjecturesForMathlib/Combinatorics/Basic.lean` (Apache-2.0). -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

/-- `c` is admissible if every finite set `A` of reals in which every four-element subset `B`
determines at least five distinct positive differences (equivalently `11 ≤ (B - B).ncard`)
contains a Sidon subset `S` with `c * |A| ≤ |S|`. Copied verbatim from `Erdos757.IsAdmissible`
in google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/757.lean` (Apache-2.0).
Erdős problem #757 asks for `sSup {c | IsAdmissible c}`. -/
def IsAdmissible (c : ℝ) : Prop := ∀ {A : Set ℝ}, A.Finite → (∀ B ⊆ A,
  B.ncard = 4 → 11 ≤ (B - B).ncard) → ∃ S ⊆ A, IsSidon S ∧ c * A.ncard ≤ (S.ncard : ℝ)

/-- Every four points of A have at least five distinct positive distances. -/
def Is45 (A : Set ℝ) : Prop := ∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard

end Erdos757EightFifteenths

namespace E757

variable {α : Type*} [DecidableEq α]

/-- The vertex set: the union of the edges (vertices in no edge are ignored). -/
def verts (E : Finset (Finset α)) : Finset α := E.biUnion id

/-- 3-uniform and linear: every edge has 3 vertices, and two edges share at most one. -/
structure IsL3 (E : Finset (Finset α)) : Prop where
  card3 : ∀ e ∈ E, e.card = 3
  linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

/-- `T` meets every edge. -/
def IsTransversal (E : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ e ∈ E, (e ∩ T).Nonempty

/-- No copy of `F₇` (edges 012, 034, 056, 135, 246 on seven distinct vertices). -/
def F7Free (E : Finset (Finset α)) : Prop :=
  ∀ g : Fin 7 → α, Function.Injective g →
    ¬ (({g 0, g 1, g 2} : Finset α) ∈ E ∧ ({g 0, g 3, g 4} : Finset α) ∈ E ∧
      ({g 0, g 5, g 6} : Finset α) ∈ E ∧ ({g 1, g 3, g 5} : Finset α) ∈ E ∧
      ({g 2, g 4, g 6} : Finset α) ∈ E)

/-- The transversal number `τ`. -/
noncomputable def tau (E : Finset (Finset α)) : ℕ :=
  sInf {k | ∃ T : Finset α, IsTransversal E T ∧ T.card = k}

/-- The class `𝒜`: linear, 3-uniform and `F₇`-free. -/
def InA (E : Finset (Finset α)) : Prop := IsL3 E ∧ F7Free E

/-- Every vertex set `S` with at least two vertices spans at most `|S| - 2` edges (the sparsity of
progression hypergraphs of `(4,5)`-sets, `apEdges_sparse` in open-problems-lab). -/
def Sparse (E : Finset (Finset α)) : Prop :=
  ∀ S : Finset α, 2 ≤ S.card → (E.filter (· ⊆ S)).card + 2 ≤ S.card

end E757

open E757 Erdos757EightFifteenths

namespace PA757

/-- A finite family of finite sets of vertices. -/
abbrev System (α : Type*) := Finset (Finset α)

/-- The supremum in Erdős 757 is at least six elevenths. -/
theorem six_elevenths_le_sSup :
    (6 / 11 : ℝ) ≤ sSup {r : ℝ | IsAdmissible r} := by
  sorry

/-- Six elevenths is itself admissible, including for the empty set. -/
theorem six_elevenths_admissible : IsAdmissible (6 / 11) := by
  sorry

/-- The finite bound with the additive four requires a nonempty input. -/
theorem sidon_nonempty {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (hne : F.Nonempty) :
    ∃ S : Finset ℝ, S ⊆ F ∧ IsSidon (S : Set ℝ) ∧ 6 * F.card + 4 ≤ 11 * S.card := by
  sorry

variable {α : Type*} [DecidableEq α] [Infinite α] {H : System α}

/-- Turcotte's I11 for linear F7-free sparse triple systems.
Here n counts nonisolated vertices, m counts edges, and τ is the least cover size. -/
theorem sparse_inequality (ha : InA H) (hs : Sparse H) :
    11 * tau H ≤ 3 * (verts H).card + 2 * H.card := by
  sorry

end PA757
