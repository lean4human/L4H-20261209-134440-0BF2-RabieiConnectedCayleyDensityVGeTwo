-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity

open Finset
open scoped BigOperators

open D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity

private theorem rabiei_weight_eq {G : Type*} [AddCommGroup G] [Fintype G] (s : G) :
    RabieiCayleyDensity.weight s = weight s := by
  unfold RabieiCayleyDensity.weight weight
  first
  | rfl
  | apply congrArg Finset.card
    exact Finset.filter_congr (fun _ _ => Iff.rfl)

private theorem rabiei_connected_eq {G : Type*} [AddCommGroup G] [Fintype G] [Nontrivial G] :
    RabieiCayleyDensity.connectedDensity (G := G) = connectedDensity (G := G) := by
  unfold RabieiCayleyDensity.connectedDensity connectedDensity
  apply Finset.sup'_congr
  · exact Finset.filter_congr (fun _ _ => Iff.rfl)
  · intro S _
    simp only [RabieiCayleyDensity.density, density, rabiei_weight_eq]

private theorem rabiei_layers_eq (p u v a : ℕ) :
    RabieiCayleyDensity.layers p u v a = layers p u v a := by
  ext i
  simp only [RabieiCayleyDensity.layers, layers, mem_filter, mem_product,
    RabieiCayleyDensity.multiplicity, multiplicity, RabieiCayleyDensity.orderHeightCount,
    killedAtHeight]

private theorem rabiei_closed_eq (p q u v a : ℕ) :
    RabieiCayleyDensity.closedDensity p q u v a = closedDensity p q u v a := by
  have hthresholds : RabieiCayleyDensity.thresholds p q u v a = thresholds p q u v a := by
    ext t
    simp only [RabieiCayleyDensity.thresholds, thresholds, mem_insert, mem_filter, mem_image,
      rabiei_layers_eq, RabieiCayleyDensity.groupSize, RabieiCayleyDensity.primitiveBound,
      RabieiCayleyDensity.layerWeight, RabieiCayleyDensity.primaryWeight,
      RabieiCayleyDensity.cyclicStrict, layerWeight, primaryWeight, cyclicStrict]
  have hpatterns : RabieiCayleyDensity.generatorPatterns p q u v a = generatorPatterns p q u v a := by
    unfold RabieiCayleyDensity.generatorPatterns generatorPatterns RabieiCayleyDensity.primitiveBound
    by_cases h : p = 2 ∧ u = 1 <;> simp only [h, if_true, if_false]
  have htotals (t : ℕ) :
      RabieiCayleyDensity.thresholdTotals p q u v a t = thresholdTotals p q u v a t := by
    have hselected :
        ((layers p u v a).filter (fun i => t ≤ RabieiCayleyDensity.layerWeight p q u v a i.1 i.2.1 i.2.2)) =
          ((layers p u v a).filter (fun i => t ≤ layerWeight p q u v a i.1 i.2.1 i.2.2)) := by
      exact Finset.filter_congr (fun _ _ => Iff.rfl)
    unfold RabieiCayleyDensity.thresholdTotals thresholdTotals
    dsimp only
    rw [rabiei_layers_eq, hselected] <;> rfl
  unfold RabieiCayleyDensity.closedDensity closedDensity
  apply Finset.sup'_congr
  · simp only [RabieiCayleyDensity.candidateIndices, candidateIndices, hthresholds, hpatterns]
  · intro i _
    simp only [RabieiCayleyDensity.candidate, candidate, htotals, RabieiCayleyDensity.groupSize,
      Nat.cast_add]

private abbrev RabieiSquare (p q a : ℕ) := RabieiCayleyDensity.Group p q 1 1 a

private theorem rabiei_square_killed {p : ℕ} [Fact p.Prime]
    (z : Primary p 1 1) : p • z = 0 := by
  simpa only [pow_one] using (primary_killed (p := p) (u := 1) (v := 1) le_rfl z)

private theorem rabiei_square_cyclic_weight {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (y : ZMod (q ^ a)) :
    RabieiCayleyDensity.weight ((0, y) : RabieiSquare p q a) = p ^ 2 * q ^ a := by
  rw [rabiei_weight_eq]
  exact weight_pure_cyclic (u := 1) (v := 1) hpq le_rfl y

private theorem rabiei_square_layer {p q a b : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {z : Primary p 1 1} (hz : z ≠ 0)
    {y : ZMod (q ^ a)} (hy : addOrderOf y = q ^ b) :
    RabieiCayleyDensity.weight ((z, y) : RabieiSquare p q a) =
      p * q ^ a - 2 * cyclicStrict q b := by
  have horder : addOrderOf z = p ^ 1 := by
    rw [pow_one]
    exact addOrderOf_eq_prime (rabiei_square_killed z) hz
  have hzero : z ∈ divisible p 0 (Primary p 1 1) := ⟨z, by simp⟩
  have hone : z ∉ divisible p 1 (Primary p 1 1) := by
    rintro ⟨x, hx⟩
    apply hz
    rw [← hx]
    simpa only [pow_one] using rabiei_square_killed x
  rw [rabiei_weight_eq]
  have hw := weight_layer (a := a) hpq (le_rfl : (1 : ℕ) ≤ 1) (r := 1) (h := 0)
    (by decide) horder hzero hone hy
  have hempty : Icc (1 : ℕ) 0 = ∅ := Finset.Icc_eq_empty_of_lt (by decide)
  simpa [layerWeight, primaryWeight, hempty, Nat.mul_comm (q ^ a) p] using hw

private theorem rabiei_square_weight_le {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (s : RabieiSquare p q a) (hs : s.1 ≠ 0) :
    RabieiCayleyDensity.weight s ≤ p * q ^ a := by
  obtain ⟨z, y⟩ := s
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (cyclic_killed (p := q) (v := a) y))
  rw [rabiei_square_layer (a := a) hpq hs hb]
  exact Nat.sub_le _ _

private theorem rabiei_square_primary_weight {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (z : Primary p 1 1) (hz : z ≠ 0) :
    RabieiCayleyDensity.weight ((z, 0) : RabieiSquare p q a) = p * q ^ a := by
  have hzero : addOrderOf (0 : ZMod (q ^ a)) = q ^ 0 := by simp
  rw [rabiei_square_layer (a := a) hpq hz hzero]
  simp [cyclicStrict]

private def rabiei_orbit {G : Type*} [AddGroup G] [DecidableEq G] (x : G) : Finset G :=
  {x, -x}

private theorem rabiei_orbit_card {G : Type*} [AddGroup G] [DecidableEq G] (x : G) :
    (rabiei_orbit x).card = if x = -x then 1 else 2 := by
  by_cases h : x = -x
  · rw [if_pos h, rabiei_orbit, insert_eq_of_mem (mem_singleton.mpr h), card_singleton]
  · rw [if_neg h, rabiei_orbit, card_insert_of_notMem (fun hx => h (mem_singleton.mp hx)),
      card_singleton]

private theorem rabiei_orbit_disjoint {G : Type*} [AddGroup G] [DecidableEq G] {x y : G}
    (hy : y ≠ x) (hyneg : y ≠ -x) : Disjoint (rabiei_orbit x) (rabiei_orbit y) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  simp only [rabiei_orbit, mem_insert, mem_singleton] at hz hz'
  rcases hz with rfl | rfl <;> rcases hz' with h | h
  · exact hy h.symm
  · exact hyneg (by simpa only [neg_neg] using (congrArg Neg.neg h).symm)
  · exact hyneg h.symm
  · exact hy (neg_injective h.symm)

private theorem rabiei_not_self_neg {p q a : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (s : RabieiSquare p q a) (hs : s.1 ≠ 0) : s ≠ -s := by
  intro h
  have hz : s.1 = -s.1 := congrArg Prod.fst h
  have ht : 2 • s.1 = 0 := by rwa [two_nsmul, add_eq_zero_iff_eq_neg]
  have ho := addOrderOf_eq_prime (rabiei_square_killed s.1) hs
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht
  rw [ho] at hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
  · exact (Fact.out : p.Prime).ne_one h1
  · exact hp2 h2

private theorem rabiei_outside_line {p q a : ℕ} [Fact p.Prime]
    (S : Finset (RabieiSquare p q a)) (hS : AddSubgroup.closure (S : Set _) = ⊤)
    (z : Primary p 1 1) : ∃ s ∈ S, s.1 ∉ AddSubgroup.zmultiples z := by
  classical
  by_contra! h
  let H := (AddSubgroup.zmultiples z).comap
    (AddMonoidHom.fst (Primary p 1 1) (ZMod (q ^ a)))
  have hclosure : AddSubgroup.closure (S : Set _) ≤ H :=
    (AddSubgroup.closure_le H).mpr (fun s hs => h s hs)
  rw [hS] at hclosure
  have htop : AddSubgroup.zmultiples z = ⊤ := by
    apply top_unique
    intro x _
    exact hclosure (AddSubgroup.mem_top ((x, 0) : RabieiSquare p q a))
  have hcard : Nat.card (AddSubgroup.zmultiples z) ≤ p := by
    rw [Nat.card_zmultiples]
    exact addOrderOf_le_of_nsmul_eq_zero (Fact.out : p.Prime).pos (rabiei_square_killed z)
  rw [htop, AddSubgroup.card_top, Nat.card_prod, Nat.card_zmod, pow_one] at hcard
  have hprod := Nat.mul_le_mul_left p (Fact.out : p.Prime).two_le
  have hp := (Fact.out : p.Prime).pos
  omega

private theorem rabiei_primary_count {p q a : ℕ} [Fact p.Prime]
    (S : Finset (RabieiSquare p q a)) (hS : RabieiCayleyDensity.admissible S) :
    (if p = 2 then 2 else 4) ≤ (S.filter fun s => s.1 ≠ 0).card := by
  classical
  -- A generating set has primary projections in at least two different directions.
  obtain ⟨x, hx, hx'⟩ := rabiei_outside_line S hS.2.2 0
  obtain ⟨y, hy, hy'⟩ := rabiei_outside_line S hS.2.2 x.1
  have hx0 : x.1 ≠ 0 := by
    intro h
    exact hx' (by rw [h]; exact AddSubgroup.zero_mem _)
  have hy0 : y.1 ≠ 0 := by
    intro h
    exact hy' (by rw [h]; exact AddSubgroup.zero_mem _)
  have hyx : y ≠ x := by
    rintro rfl
    exact hy' (AddSubgroup.mem_zmultiples _)
  have hyneg : y ≠ -x := by
    rintro rfl
    exact hy' (AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples _))
  by_cases hp2 : p = 2
  · rw [if_pos hp2, ← Finset.card_pair hyx.symm]
    apply Finset.card_le_card
    intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact mem_filter.mpr ⟨hx, hx0⟩
    · exact mem_filter.mpr ⟨hy, hy0⟩
  · have hcard : (rabiei_orbit x ∪ rabiei_orbit y).card = 4 := by
      rw [card_union_of_disjoint (rabiei_orbit_disjoint hyx hyneg), rabiei_orbit_card,
        rabiei_orbit_card, if_neg (rabiei_not_self_neg hp2 x hx0),
        if_neg (rabiei_not_self_neg hp2 y hy0)]
    rw [if_neg hp2, ← hcard]
    apply Finset.card_le_card
    intro s hs
    simp only [mem_union, rabiei_orbit, mem_insert, mem_singleton] at hs
    rcases hs with (rfl | rfl) | (rfl | rfl)
    · exact mem_filter.mpr ⟨hx, hx0⟩
    · exact mem_filter.mpr ⟨hS.2.1 x hx, neg_ne_zero.mpr hx0⟩
    · exact mem_filter.mpr ⟨hy, hy0⟩
    · exact mem_filter.mpr ⟨hS.2.1 y hy, neg_ne_zero.mpr hy0⟩

private def rabiei_cyclic_displacements (p q a : ℕ) [NeZero (q ^ a)] :
    Finset (RabieiSquare p q a) :=
  ((univ : Finset (ZMod (q ^ a))).erase 0).map
    ⟨fun y => (0, y), fun _ _ h => congrArg Prod.snd h⟩

private theorem rabiei_mem_cyclic_displacements {p q a : ℕ} [NeZero (q ^ a)]
    (s : RabieiSquare p q a) :
    s ∈ rabiei_cyclic_displacements p q a ↔ s.1 = 0 ∧ s.2 ≠ 0 := by
  constructor
  · intro hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hs
    exact ⟨rfl, (Finset.mem_erase.mp hy).1⟩
  · rintro ⟨h₁, h₂⟩
    exact Finset.mem_map.mpr ⟨s.2, Finset.mem_erase.mpr ⟨h₂, mem_univ _⟩, Prod.ext h₁.symm rfl⟩

private theorem rabiei_cyclic_displacements_card (p q a : ℕ) [NeZero (q ^ a)] :
    (rabiei_cyclic_displacements p q a).card = q ^ a - 1 := by
  simp [rabiei_cyclic_displacements, Finset.card_erase_of_mem, ZMod.card]

private theorem rabiei_ratio_le {N W M k m n total : ℚ}
    (hN : 0 < N) (hW : W ≤ N) (hM : 0 ≤ M) (hk : 0 < k) (hm₀ : 0 ≤ m)
    (hm : m ≤ M) (hn : k ≤ n) (htotal : total ≤ m * N + n * W) :
    total / (N * (m + n)) ≤ (M * N + k * W) / (N * (M + k)) := by
  have hmn : m * k ≤ M * n :=
    (mul_le_mul_of_nonneg_right hm hk.le).trans (mul_le_mul_of_nonneg_left hn hM)
  have hden : 0 < M + k := add_pos_of_nonneg_of_pos hM hk
  have hden' : 0 < m + n := add_pos_of_nonneg_of_pos hm₀ (hk.trans_le hn)
  -- After cross multiplication the gain is (N - W) * (M * n - m * k).
  have hcross : total * (M + k) ≤ (M * N + k * W) * (m + n) := by
    refine (mul_le_mul_of_nonneg_right htotal hden.le).trans ?_
    nlinarith only [mul_nonneg (sub_nonneg.mpr hW) (sub_nonneg.mpr hmn)]
  apply (div_le_div_iff₀ (mul_pos hN hden') (mul_pos hN hden)).mpr
  calc
    total * (N * (M + k)) = N * (total * (M + k)) := by ring
    _ ≤ N * ((M * N + k * W) * (m + n)) := mul_le_mul_of_nonneg_left hcross hN.le
    _ = (M * N + k * W) * (N * (m + n)) := by ring

private theorem rabiei_square_card (p q a : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Fintype.card (RabieiSquare p q a) = p ^ 2 * q ^ a := by
  simp [Fintype.card_prod, ZMod.card, pow_one, pow_two]

private theorem rabiei_square_upper {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (S : Finset (RabieiSquare p q a)) (hS : RabieiCayleyDensity.admissible S) :
    RabieiCayleyDensity.density S ≤ RabieiCayleyDensity.elementaryDensity p q a := by
  classical
  let A := S.filter (fun s => s.1 = 0)
  let R := S.filter (fun s => s.1 ≠ 0)
  let N := p ^ 2 * q ^ a
  let W := p * q ^ a
  let M := q ^ a - 1
  let k : ℕ := if p = 2 then 2 else 4
  have hA : A.card ≤ M := by
    change A.card ≤ q ^ a - 1
    rw [← rabiei_cyclic_displacements_card p q a]
    apply Finset.card_le_card
    intro s hs
    obtain ⟨hS', hfst⟩ := Finset.mem_filter.mp hs
    refine (rabiei_mem_cyclic_displacements s).mpr ⟨hfst, ?_⟩
    intro hsnd
    exact hS.1 ((Prod.ext hfst hsnd : s = 0) ▸ hS')
  have hR : k ≤ R.card := rabiei_primary_count S hS
  have hAweights : (∑ s ∈ A, (RabieiCayleyDensity.weight s : ℚ)) = A.card * (N : ℚ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (N : ℚ)), Finset.sum_const, nsmul_eq_mul]
    intro s hs
    have hfst := (Finset.mem_filter.mp hs).2
    obtain ⟨z, y⟩ := s
    change z = 0 at hfst
    subst z
    rw [rabiei_square_cyclic_weight hpq]
  have hRweights : (∑ s ∈ R, (RabieiCayleyDensity.weight s : ℚ)) ≤ R.card * (W : ℚ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := R) (g := fun _ => (W : ℚ)) fun s hs => by
        exact_mod_cast rabiei_square_weight_le hpq s (Finset.mem_filter.mp hs).2)
  have htotal : (∑ s ∈ S, (RabieiCayleyDensity.weight s : ℚ)) ≤
      A.card * (N : ℚ) + R.card * (W : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun s => s.1 = 0), hAweights]
    exact add_le_add_left hRweights _
  have hN : 0 < N :=
    Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (pow_pos (Fact.out : q.Prime).pos _)
  have hNW : W ≤ N := by
    dsimp only [N, W]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) p)
  have hk : 0 < k := by dsimp only [k]; split <;> decide
  have hratio := rabiei_ratio_le (N := (N : ℚ)) (W := (W : ℚ)) (M := (M : ℚ))
    (k := (k : ℚ)) (m := (A.card : ℚ)) (n := (R.card : ℚ))
    (by exact_mod_cast hN) (by exact_mod_cast hNW) (by positivity)
    (by exact_mod_cast hk) (by positivity) (by exact_mod_cast hA) (by exact_mod_cast hR) htotal
  have hcard : A.card + R.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun s => s.1 = 0)
  unfold RabieiCayleyDensity.density RabieiCayleyDensity.elementaryDensity
  rw [rabiei_square_card, ← hcard]
  simpa only [N, W, M, k, Nat.cast_add, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using hratio

private theorem rabiei_square_attains {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    [Fact (1 < p ^ 1)] (hpq : p ≠ q) :
    ∃ S : Finset (RabieiSquare p q a), RabieiCayleyDensity.admissible S ∧
      RabieiCayleyDensity.density S = RabieiCayleyDensity.elementaryDensity p q a := by
  classical
  let x : RabieiSquare p q a := ((1, 0), 0)
  let y : RabieiSquare p q a := ((0, 1), 0)
  let A := rabiei_cyclic_displacements p q a
  let R := rabiei_orbit x ∪ rabiei_orbit y
  have hx : x.1 ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Prod.fst h)
  have hy : y.1 ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Prod.snd h)
  have hyx : y ≠ x := by
    intro h
    exact zero_ne_one (congrArg (fun s : RabieiSquare p q a => s.1.1) h)
  have hyneg : y ≠ -x := by
    intro h
    have hcoord : (1 : ZMod (p ^ 1)) = -0 :=
      congrArg (fun s : RabieiSquare p q a => s.1.2) h
    exact one_ne_zero (hcoord.trans neg_zero)
  have hR (s : RabieiSquare p q a) (hs : s ∈ R) : s.1 ≠ 0 ∧ s.2 = 0 := by
    simp only [R, mem_union, rabiei_orbit, mem_insert, mem_singleton] at hs
    rcases hs with (rfl | rfl) | (rfl | rfl)
    · exact ⟨hx, rfl⟩
    · exact ⟨neg_ne_zero.mpr hx, neg_zero⟩
    · exact ⟨hy, rfl⟩
    · exact ⟨neg_ne_zero.mpr hy, neg_zero⟩
  have hdis : Disjoint A R := by
    rw [Finset.disjoint_left]
    intro s hsA hsR
    exact (hR s hsR).1 ((rabiei_mem_cyclic_displacements s).mp hsA).1
  have hRcard : R.card = if p = 2 then 2 else 4 := by
    dsimp only [R]
    rw [card_union_of_disjoint (rabiei_orbit_disjoint hyx hyneg), rabiei_orbit_card x,
      rabiei_orbit_card y]
    by_cases hp2 : p = 2
    · have hneg (z : Primary p 1 1) : -z = z := by
        subst p
        exact Prod.ext (ZMod.neg_eq_self_mod_two _) (ZMod.neg_eq_self_mod_two _)
      have hxn : x = -x := Prod.ext (hneg x.1).symm (by simp [x])
      have hyn : y = -y := Prod.ext (hneg y.1).symm (by simp [y])
      rw [if_pos hxn, if_pos hyn, if_pos hp2]
    · rw [if_neg (rabiei_not_self_neg hp2 x hx), if_neg (rabiei_not_self_neg hp2 y hy), if_neg hp2]
  refine ⟨A ∪ R, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    rcases Finset.mem_union.mp h with hA | hR'
    · exact ((rabiei_mem_cyclic_displacements (0 : RabieiSquare p q a)).mp hA).2 rfl
    · exact (hR 0 hR').1 rfl
  · intro s hs
    rcases Finset.mem_union.mp hs with hA | hR'
    · obtain ⟨h₁, h₂⟩ := (rabiei_mem_cyclic_displacements s).mp hA
      have hneg₁ : (-s).1 = 0 := by
        change -s.1 = 0
        rw [h₁, neg_zero]
      exact Finset.mem_union_left R ((rabiei_mem_cyclic_displacements (-s)).mpr
        ⟨hneg₁, neg_ne_zero.mpr h₂⟩)
    · apply Finset.mem_union_right A
      simp only [R, mem_union, rabiei_orbit, mem_insert, mem_singleton] at hR' ⊢
      rcases hR' with (rfl | rfl) | (rfl | rfl) <;> simp
  · let H := AddSubgroup.closure ((A ∪ R : Finset (RabieiSquare p q a)) : Set _)
    have hxH : x ∈ H := AddSubgroup.subset_closure (by simp [R, rabiei_orbit])
    have hyH : y ∈ H := AddSubgroup.subset_closure (by simp [R, rabiei_orbit])
    apply top_unique
    intro s _
    have hvert : ((0, s.2) : RabieiSquare p q a) ∈ H := by
      by_cases hs : s.2 = 0
      · rw [hs]
        exact H.zero_mem
      · apply AddSubgroup.subset_closure
        exact Finset.mem_union_left R ((rabiei_mem_cyclic_displacements _).mpr ⟨rfl, hs⟩)
    have hsum : s = s.1.1.val • x + s.1.2.val • y + (0, s.2) := by
      apply Prod.ext
      · apply Prod.ext <;> simp [x, y, nsmul_eq_mul, ZMod.natCast_zmod_val]
      · simp [x, y, nsmul_eq_mul]
    rw [hsum]
    exact H.add_mem (H.add_mem (H.nsmul_mem hxH _) (H.nsmul_mem hyH _)) hvert
  · have hAweights : (∑ s ∈ A, (RabieiCayleyDensity.weight s : ℚ)) =
        A.card * ((p ^ 2 * q ^ a : ℕ) : ℚ) := by
      rw [Finset.sum_congr rfl (g := fun _ => ((p ^ 2 * q ^ a : ℕ) : ℚ)),
        Finset.sum_const, nsmul_eq_mul]
      intro s hs
      have hfst := ((rabiei_mem_cyclic_displacements s).mp hs).1
      obtain ⟨z, w⟩ := s
      change z = 0 at hfst
      subst z
      rw [rabiei_square_cyclic_weight hpq]
    have hRweights : (∑ s ∈ R, (RabieiCayleyDensity.weight s : ℚ)) =
        R.card * ((p * q ^ a : ℕ) : ℚ) := by
      rw [Finset.sum_congr rfl (g := fun _ => ((p * q ^ a : ℕ) : ℚ)),
        Finset.sum_const, nsmul_eq_mul]
      intro s hs
      obtain ⟨h₁, h₂⟩ := hR s hs
      obtain ⟨z, w⟩ := s
      change w = 0 at h₂
      subst w
      rw [rabiei_square_primary_weight hpq z h₁]
    unfold RabieiCayleyDensity.density RabieiCayleyDensity.elementaryDensity
    rw [Finset.card_union_of_disjoint hdis, Finset.sum_union hdis, hAweights, hRweights,
      rabiei_square_card, show A.card = q ^ a - 1 from rabiei_cyclic_displacements_card p q a,
      hRcard]
    simp only [Nat.cast_add, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm]

private theorem rabiei_elementary {p q a : ℕ} [Fact p.Prime] [Fact q.Prime]
    [Fact (1 < p ^ 1)] (hpq : p ≠ q) :
    RabieiCayleyDensity.connectedDensity (G := RabieiSquare p q a) =
      RabieiCayleyDensity.elementaryDensity p q a := by
  classical
  unfold RabieiCayleyDensity.connectedDensity
  apply le_antisymm
  · apply (Finset.sup'_le_iff _ RabieiCayleyDensity.density).mpr
    intro S hS
    exact rabiei_square_upper hpq S (Finset.mem_filter.mp hS).2
  · obtain ⟨S, hS, hval⟩ := rabiei_square_attains (a := a) hpq
    rw [← hval]
    exact Finset.le_sup' RabieiCayleyDensity.density (Finset.mem_filter.mpr ⟨mem_univ _, hS⟩)

theorem wishpool_solution : wishpool_target_prop := by
  intro p q u v a hp hq hpq hu huv ha
  dsimp only
  letI : NeZero (p ^ u) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  letI : NeZero (p ^ v) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  letI : NeZero (q ^ a) := ⟨pow_ne_zero _ hq.out.ne_zero⟩
  letI : Fact (1 < p ^ v) := ⟨Nat.one_lt_pow (by omega : v ≠ 0) hp.out.one_lt⟩
  by_cases hv : v = 1
  · have hu1 : u = 1 := by omega
    subst v
    subst u
    rw [if_pos rfl]
    exact rabiei_elementary hpq
  · rw [if_neg hv, rabiei_connected_eq, rabiei_closed_eq]
    have hv2 : 2 ≤ v := by omega
    have highProof : D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.claim :=
      D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.result
    unfold D5.S3.Combinatorics.Graph.PowerGraphs.RabieiConnectedCayleyDensity.claim at highProof
    exact (highProof p q u v a hpq hu huv hv2 ha).1
