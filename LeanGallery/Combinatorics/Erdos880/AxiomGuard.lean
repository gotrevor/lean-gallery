/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanGallery.Combinatorics.Erdos880.Statement
import LeanGallery.Combinatorics.Erdos880.Kneser
import LeanGallery.Combinatorics.Erdos880.DensityKneser

/-!
# Axiom guard (regression test)

`#print axioms` only emits an `info` message — a `sorry`/`axiom` regression would still *build*. The
`#guard_msgs` wrappers below pin the **exact** axiom list of every load-bearing theorem, so if anyone
ever reintroduces `sorryAx` (or any new axiom) the build **fails** here. This is the permanent,
build-enforced statement of "the whole resolution is kernel-pure".

Expected axioms for every headline: `[propext, Classical.choice, Quot.sound]` — the three mathlib
foundations, nothing else (no `sorryAx`, no `native_decide`/`ofReduceBool`, no cited `axiom`).
-/

namespace LeanGallery.Combinatorics.Erdos880

-- k ≥ 3 negative answer (the headline).
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880

-- k = 2 bounded-gaps case.
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_order_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_order_two

-- Strengthening: basis of order exactly h.
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_exact_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_exact_order

-- Quantitative companion: HHP07 Theorem 3, k(h) ≥ 2^{h-2}+h-1 (witness form).
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_thm3_kh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_thm3_kh

-- HHP07 Theorem 4, f(h) ≥ 2^{h-2}+h-1 (restricted order exactly 2^{h-2}+h-1, witness form).
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_thm4_fh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_thm4_fh

-- HHP07 Theorem 4 sharp: ord_r(constA h) = 2^{h-2}+h-1 exactly.
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_thm4_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_thm4_exact

-- Faithful Δ form (k ≥ 3): Δ(restrictedSums (constA h) h) = +∞ (HHP07 Theorem 1(ii), the actual limsup).
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_delta

-- Faithful Δ form (k = 2): Δ(restrictedSums A 2) ≤ 2 (HHP07 Theorem 1(i)).
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_order_two_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms erdos_880_order_two_delta

-- Faithfulness certificate: EvGapLe = textbook Nat.nth gap-sequence bound (so Delta = limsup).
/-- info: 'LeanGallery.Combinatorics.Erdos880.evGapLe_iff_nth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms evGapLe_iff_nth

-- Non-construction frontier: Δ(restrictedSums A k) is antitone in k (toward HHP07 Conjecture 6).
/-- info: 'LeanGallery.Combinatorics.Erdos880.Delta_restrictedSums_anti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Delta_restrictedSums_anti

-- HHP07 Proposition 7 (+1 form): Δ(3×A) ≤ Δ(2×A) + 1 for every infinite set of positive integers.
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_prop7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_prop7

-- HHP07 Proposition 5 (exact-fold): Δ(h₀×A) finite ⟹ Δ(h×A) finite for h ≥ h₀.
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_prop5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_prop5

-- HHP07 Theorem 9 (one-step structural core): pairwise-disjoint (h+1)-rep family ⟹ Δ((h+g)×A) ≤ Δ(h×A).
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_thm9_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_thm9_step

-- The Erdős–Rado sunflower lemma (mathlib has none): > r!·k^r sets of card ≤ r contain a k-sunflower.
/-- info: 'LeanGallery.Combinatorics.Erdos880.sunflower_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sunflower_exists

-- HHP07 Theorem 9, one step reduced to the density estimate: a large equal-sum (h+1)-subset family of
-- S ⊆ A yields ∃ h', h < h' ≤ 2h+1 ∧ Δ(h'×A) ≤ Δ(h×A) (via Erdős–Rado + the sunflower bridge).
/-- info: 'LeanGallery.Combinatorics.Erdos880.exists_fold_Delta_le_of_equal_sum_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms exists_fold_Delta_le_of_equal_sum_family

-- HHP07 Theorem 8 (UNCONDITIONAL): Δ(h₀×A) finite ⟹ an increasing sequence (hⱼ) with Δ(hⱼ×A)
-- non-increasing. Full chain: Erdős–Rado sunflower + density estimate (D1+D2+D3) + iteration.
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_thm8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_thm8

-- HHP07 Theorem 9 (UNCONDITIONAL, PRECISE bounds): the sequence with hⱼ+2 ≤ hⱼ₊₁ ≤ hⱼ+h₀+1 and
-- Δ(hⱼ₊₁×A) ≤ Δ(hⱼ×A). Fixed (h₀+1)-sized sunflower objects give the exact paper increment.
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_thm9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_thm9

-- Faithful Δ form (HHP07 Theorem 3): Δ(l × A) = +∞ for every fold l ≤ 2^{h-2}+h-2.
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_thm3_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_thm3_delta

-- Faithful Δ-transition (HHP07 Theorem 4): Δ jumps +∞ → finite exactly at the restricted order.
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_thm4_delta_transition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms erdos_880_thm4_delta_transition

-- HHP07 Theorem 10 (CONDITIONAL on the OPEN Conjecture 2 and on the cited Kneser input). Both are
-- named hypothesis `Prop`s (`Conjecture2`, `KneserDensityResidue`), not axioms, so the headline and
-- everything downstream (the `g ≤ jh` arithmetic, affine Δ-descent, and the k/k₁ sInf framing) are
-- trust-base only. This guard pins that no axiom (and no sorryAx) enters.
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_thm10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_thm10

-- The k/k₁ sandwich (Thm 10 + its unconditional lower companion), under the same two hypotheses.
/-- info: 'LeanGallery.Combinatorics.Erdos880.erdos_880_thm10_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms erdos_880_thm10_sandwich

-- The Kneser-dependent reduction, a theorem from `KneserDensityResidue` with `g ≤ jh` derived in-proof.
/-- info: 'LeanGallery.Combinatorics.Erdos880.thm10_kneser_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms thm10_kneser_descent

-- The LOWER half of the sandwich, k(h) ≤ k₁(β,h), is UNCONDITIONAL (no Kneser input).
/-- info: 'LeanGallery.Combinatorics.Erdos880.kFun_le_k1Fun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kFun_le_k1Fun

-- The affine descent of Δ (the core of Theorem 10's downstream half).
/-- info: 'LeanGallery.Combinatorics.Erdos880.Delta_descent_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Delta_descent_lt_top

-- The `g ≤ jh` modulus bookkeeping of density-Kneser.
/-- info: 'LeanGallery.Combinatorics.Erdos880.kneser_g_le_of_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kneser_g_le_of_density

-- Sumset composition `j·(h·A) = (jh)·A` (the paper's `jB = jhA`).
/-- info: 'LeanGallery.Combinatorics.Erdos880.sumset_sumset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumset_sumset

-- Affine descent of the ordinary sumset `k·(a₀+g·A₁) = k·a₀ + g·(k·A₁)`.
/-- info: 'LeanGallery.Combinatorics.Erdos880.sumset_affine_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumset_affine_image

-- The AP→ℕ cofinite descent: `jhA` cofinite within its mod-g AP ⟹ `jhA₁ ∼ ℕ`.
/-- info: 'LeanGallery.Combinatorics.Erdos880.cofinite_of_finite_ap_diff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms cofinite_of_finite_ap_diff

-- Lower-density substrate: a set containing an AP / a g-periodic set has density ≥ 1/g; the j-fold
-- sumset of a g-periodic set is g-periodic; exact density of a residue class (1/g), of a union of
-- residue classes (|R|/g), and of any g-periodic set.
/-- info: 'LeanGallery.Combinatorics.Erdos880.lowerDensity_ge_inv_of_AP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms lowerDensity_ge_inv_of_AP
/-- info: 'LeanGallery.Combinatorics.Erdos880.lowerDensity_ge_inv_of_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms lowerDensity_ge_inv_of_periodic
/-- info: 'LeanGallery.Combinatorics.Erdos880.sumset_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumset_periodic
/-- info: 'LeanGallery.Combinatorics.Erdos880.lowerDensity_residueClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms lowerDensity_residueClass
/-- info: 'LeanGallery.Combinatorics.Erdos880.lowerDensity_unionResidues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms lowerDensity_unionResidues
/-- info: 'LeanGallery.Combinatorics.Erdos880.lowerDensity_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerDensity_periodic

-- The density-Kneser clause (a) reduced to a finite residue-cardinality inequality: for g-periodic B,
-- |res(jB)| ≥ j·|res B| − (j−1) ⟹ j·d(B) − (j−1)/g ≤ d(jB).
/-- info: 'LeanGallery.Combinatorics.Erdos880.lowerDensity_sumset_ge_of_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms lowerDensity_sumset_ge_of_card

-- Residue bridge (`DensityKneser.lean`): res(jB) = the j-fold ℤ/gℤ sumset of res(B), the card bridge
-- to the ℕ-residue filter, and the exact density d(jB) = |iterAdd(resZ B) j|/g.
/-- info: 'LeanGallery.Combinatorics.Erdos880.resZ_sumset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resZ_sumset
/-- info: 'LeanGallery.Combinatorics.Erdos880.resZ_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resZ_card_eq
/-- info: 'LeanGallery.Combinatorics.Erdos880.lowerDensity_sumset_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lowerDensity_sumset_eq

-- The density-Kneser clause (a) PROVEN for prime modulus (non-saturating), and its unconditional
-- strengthening min(1, j·d(B)−(j−1)/p) ≤ d(jB): the prime-modulus case of `KneserDensityResidue`'s
-- density clause, from iterated Cauchy–Davenport.
/-- info: 'LeanGallery.Combinatorics.Erdos880.lowerDensity_sumset_ge_prime' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms lowerDensity_sumset_ge_prime
/-- info: 'LeanGallery.Combinatorics.Erdos880.lowerDensity_sumset_ge_prime_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms lowerDensity_sumset_ge_prime_min

-- The Dyson e-transform engine of finite Kneser: the two invariants — sumset only shrinks, and
-- |s|+|t| is preserved — proven kernel-pure.
/-- info: 'Erdos880Kneser.etransform_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos880Kneser.etransform_card
/-- info: 'Erdos880Kneser.etransform_sumset_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos880Kneser.etransform_sumset_subset

-- The sumset stabilizer (period) API — the `H` of Kneser, absent from mathlib: a finite AddSubgroup
-- whose elements fix the sumset. Kernel-pure, the keystone for assembling finite Kneser.
-- Iterated Cauchy–Davenport (prime modulus): |jS| ≥ min(p, j|S|−(j−1)). From mathlib's
-- ZMod.cauchy_davenport. Kernel-pure.
/-- info: 'Erdos880Kneser.iterated_cauchy_davenport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos880Kneser.iterated_cauchy_davenport

/-- info: 'Erdos880Kneser.addStab_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos880Kneser.addStab_finite
/-- info: 'Erdos880Kneser.vadd_mem_of_mem_addStab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos880Kneser.vadd_mem_of_mem_addStab

-- The non-representability crux.
/-- info: 'LeanGallery.Combinatorics.Erdos880.constA_not_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms constA_not_repr

-- The number-theoretic core.
/-- info: 'LeanGallery.Combinatorics.Erdos880.binary_min_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms binary_min_rep

-- Its general form (minimal-weight rep = binary digits).
/-- info: 'LeanGallery.Combinatorics.Erdos880.binary_rep_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms binary_rep_unique

end LeanGallery.Combinatorics.Erdos880
