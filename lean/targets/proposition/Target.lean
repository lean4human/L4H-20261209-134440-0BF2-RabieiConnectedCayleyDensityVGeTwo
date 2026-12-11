import Mathlib

open Finset
open scoped BigOperators

/-- The additive model of the three cyclic factors in the question. -/
abbrev RabieiCayleyDensity.Group (p q u v a : ℕ) :=
  (ZMod (p ^ u) × ZMod (p ^ v)) × ZMod (q ^ a)

/-- The number of vertices for which displacement `s` gives a power-graph edge,
when `s ≠ 0`. The ordinary power graph uses containment of cyclic subgroups. -/
noncomputable def RabieiCayleyDensity.weight {G : Type*} [AddCommGroup G] [Fintype G]
    (s : G) : ℕ := by
  classical
  exact (univ.filter fun x : G =>
    AddSubgroup.zmultiples x ≤ AddSubgroup.zmultiples (x + s) ∨
      AddSubgroup.zmultiples (x + s) ≤ AddSubgroup.zmultiples x).card

def RabieiCayleyDensity.admissible {G : Type*} [AddCommGroup G] (S : Finset G) : Prop :=
  0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ AddSubgroup.closure (S : Set G) = ⊤

noncomputable def RabieiCayleyDensity.density {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) : ℚ :=
  (∑ s ∈ S, (RabieiCayleyDensity.weight s : ℚ)) / ((Fintype.card G : ℚ) * (S.card : ℚ))

noncomputable def RabieiCayleyDensity.connectedDensity {G : Type*}
    [AddCommGroup G] [Fintype G] [Nontrivial G] : ℚ := by
  classical
  refine ((univ : Finset (Finset G)).filter RabieiCayleyDensity.admissible).sup' ?_ RabieiCayleyDensity.density
  refine ⟨(univ : Finset G).erase 0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  refine ⟨by simp, ?_, ?_⟩
  · intro s hs
    exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hs).1, mem_univ _⟩
  · apply top_unique
    intro x _
    by_cases hx : x = 0
    · subst x
      exact AddSubgroup.zero_mem _
    · exact AddSubgroup.subset_closure (mem_erase.mpr ⟨hx, mem_univ _⟩)

def RabieiCayleyDensity.groupSize (p q u v a : ℕ) : ℕ := p ^ (u + v) * q ^ a

def RabieiCayleyDensity.primitiveBound (p q v a : ℕ) : ℕ := p ^ v * q ^ a

/-- `E(r,h)` in the formula. Subtraction on the exponents is truncated. -/
def RabieiCayleyDensity.orderHeightCount (p u v r h : ℕ) : ℕ :=
  p ^ (min r (u - h) + min r (v - h))

def RabieiCayleyDensity.multiplicity (p u v r h : ℕ) : ℕ :=
  (RabieiCayleyDensity.orderHeightCount p u v r h - RabieiCayleyDensity.orderHeightCount p u v (r - 1) h) -
    (RabieiCayleyDensity.orderHeightCount p u v r (h + 1) - RabieiCayleyDensity.orderHeightCount p u v (r - 1) (h + 1))

def RabieiCayleyDensity.primaryWeight (p u v r h : ℕ) : ℕ :=
  p ^ r + (p - 1) * p ^ (r - 1) * (∑ j ∈ Icc 1 h, p ^ (min j u + min j v))

def RabieiCayleyDensity.cyclicMultiplicity (q b : ℕ) : ℕ :=
  if b = 0 then 1 else (q - 1) * q ^ (b - 1)

def RabieiCayleyDensity.cyclicStrict (q b : ℕ) : ℕ :=
  if b = 0 then 0 else q ^ (b - 1)

def RabieiCayleyDensity.layerWeight (p q u v a r h b : ℕ) : ℕ :=
  q ^ a * RabieiCayleyDensity.primaryWeight p u v r h - 2 * p ^ (r - 1) * RabieiCayleyDensity.cyclicStrict q b

abbrev RabieiCayleyDensity.Layer := ℕ × ℕ × ℕ

def RabieiCayleyDensity.layers (p u v a : ℕ) : Finset RabieiCayleyDensity.Layer :=
  ((Icc 1 v).product ((Icc 1 (v - 1)).product (Icc 0 a))).filter
    (fun i => 0 < RabieiCayleyDensity.multiplicity p u v i.1 i.2.1)

def RabieiCayleyDensity.thresholds (p q u v a : ℕ) : Finset ℕ :=
  insert (RabieiCayleyDensity.groupSize p q u v a)
    (((RabieiCayleyDensity.layers p u v a).image (fun i => RabieiCayleyDensity.layerWeight p q u v a i.1 i.2.1 i.2.2)).filter
      (fun t => RabieiCayleyDensity.primitiveBound p q v a < t))

/-- The pair of totals `(M(t), Z(t))` in the formula. -/
def RabieiCayleyDensity.thresholdTotals (p q u v a t : ℕ) : ℕ × ℕ :=
  let I := (RabieiCayleyDensity.layers p u v a).filter (fun i => t ≤ RabieiCayleyDensity.layerWeight p q u v a i.1 i.2.1 i.2.2)
  (q ^ a - 1 + ∑ i ∈ I, RabieiCayleyDensity.multiplicity p u v i.1 i.2.1 * RabieiCayleyDensity.cyclicMultiplicity q i.2.2,
    RabieiCayleyDensity.groupSize p q u v a * (q ^ a - 1) +
      ∑ i ∈ I, RabieiCayleyDensity.multiplicity p u v i.1 i.2.1 * RabieiCayleyDensity.cyclicMultiplicity q i.2.2 *
        RabieiCayleyDensity.layerWeight p q u v a i.1 i.2.1 i.2.2)

def RabieiCayleyDensity.generatorPatterns (p q u v a : ℕ) : Finset (ℕ × ℕ) :=
  let W := RabieiCayleyDensity.primitiveBound p q v a
  insert (4, 4 * W)
    (if p = 2 ∧ u = 1 then {(3, 2 * W + 2 * q ^ a)} else ∅)

def RabieiCayleyDensity.candidateIndices (p q u v a : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  (RabieiCayleyDensity.thresholds p q u v a).product (RabieiCayleyDensity.generatorPatterns p q u v a)

def RabieiCayleyDensity.candidate (p q u v a : ℕ) (i : ℕ × (ℕ × ℕ)) : ℚ :=
  let totals := RabieiCayleyDensity.thresholdTotals p q u v a i.1
  ((totals.2 + i.2.2 : ℕ) : ℚ) /
    ((RabieiCayleyDensity.groupSize p q u v a : ℚ) * ((totals.1 + i.2.1 : ℕ) : ℚ))

def RabieiCayleyDensity.closedDensity (p q u v a : ℕ) : ℚ :=
  (RabieiCayleyDensity.candidateIndices p q u v a).sup'
    (by
      exact ⟨(RabieiCayleyDensity.groupSize p q u v a, 4, 4 * RabieiCayleyDensity.primitiveBound p q v a),
        mem_product.mpr ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩)
    (RabieiCayleyDensity.candidate p q u v a)

/-- Parameter formula on the elementary abelian square branch. -/
def RabieiCayleyDensity.elementaryDensity (p q a : ℕ) : ℚ :=
  let Q := q ^ a
  let N := p ^ 2 * Q
  let k : ℕ := if p = 2 then 2 else 4
  ((N * (Q - 1) + k * p * Q : ℕ) : ℚ) /
    ((N : ℚ) * ((Q - 1 + k : ℕ) : ℚ))

/-- The full parameter range of the open problem on printed page fourteen. -/
def wishpool_target_prop : Prop :=
  ∀ (p q u v a : ℕ) [Fact p.Prime] [Fact q.Prime],
    p ≠ q → ∀ (hu : 1 ≤ u) (huv : u ≤ v), 1 ≤ a →
    letI : NeZero (p ^ u) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    letI : NeZero (p ^ v) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    letI : NeZero (q ^ a) := ⟨pow_ne_zero _ (Fact.out : q.Prime).ne_zero⟩
    letI : Fact (1 < p ^ v) :=
      ⟨Nat.one_lt_pow (by omega : v ≠ 0) (Fact.out : p.Prime).one_lt⟩
    RabieiCayleyDensity.connectedDensity (G := RabieiCayleyDensity.Group p q u v a) =
      if v = 1 then RabieiCayleyDensity.elementaryDensity p q a
      else RabieiCayleyDensity.closedDensity p q u v a
