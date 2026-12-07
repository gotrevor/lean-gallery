/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanGallery.Combinatorics.Erdos880.Delta
import LeanGallery.Combinatorics.Erdos880.Basic

/-!
# HHP07 Theorem 10 — the conditional density transfer (Burr–Erdős #880, the final HHP07 result)

This file formalizes **HHP07 Theorem 10**, the last theorem of the paper. It is a *conditional* result: the authors prove it **assuming their Conjecture 2** (which is
OPEN — `k(h)` is known finite only for `h = 2`). The statement:

> **Theorem 10.** Assume Conjecture 2. Then for every real `β` with `0 < β ≤ 1` and every positive
> integer `h`,  `k₁(β, h) ≤ k(⌈(1/β)(1 + 1/h)⌉ · h)`.

Here `k(h)` is HHP07's `max_{hA ∼ ℕ} min{k : Δ(k×A) < ∞}` and `k₁(β,h)` the analogue with the weaker
hypothesis `d(hA) ≥ β` (lower asymptotic density), `d` = `liminf |A∩[1,x]|/x`.

## What is proven here vs. cited

The proof of Theorem 10 in HHP07 (paper §2, p.8) runs:
1. set `j = ⌈(1/β)(1+1/h)⌉`, so `j·d(hA) > 1 ≥ d(jhA)`;
2. **Kneser's theorem on addition of sequences of integers** (density form) ⟹ a modulus `g ≥ 1` and an
   integer sequence `B₁ ⊇ hA` with `g + B₁ ⊆ B₁`, `jB₁∖jB` finite, and `g ≤ jh`;
3. **Kneser's theorem on addition of sets in `ℤ/gℤ`** (finite form) ⟹ the image `Ā ⊆ ℤ/gℤ` is a single
   residue, i.e. `A ⊆ a₀ + gℤ`; set `A₁ = {(a−a₀)/g : a ∈ A}`, then `(jh)A₁ ∼ ℕ`;
4. Conjecture 2 ⟹ `Δ(k(jh)×A₁) < ∞`, and the **affine descent** `A = a₀ + g·A₁` carries this back to
   `Δ(k(jh)×A) < ∞`.

Steps **(2)–(3)** are the two Kneser theorems, *neither of which is in mathlib* (mathlib has no Kneser
theorem and no sumset-stabilizer API as of 2026-06). The **raw content of those two theorems** — the
density inequality `d(jB₁) ≥ j·d(B₁) − (j−1)/g`, the single-residue conclusion `|Ā| = 1`, and the
AP-cofiniteness `jhA ∼ jB₁` — is the single cited literature input, stated as the named hypothesis
`Prop` `KneserDensityResidue` below (a hypothesis of the headline, **not** an `axiom`).

**Every elementary digestion step is proven here, kernel-pure**: the modulus bound `g ≤ jh`
(`kneser_g_le_of_density`, from the density inequality), the sumset identity `jB = jhA`
(`sumset_sumset`), the AP→ℕ cofinite descent `jhA ∼ jB₁ ⟹ jhA₁ ∼ ℕ` (`cofinite_of_finite_ap_diff`),
the residue→affine step (`affine_image_of_mod`), and the affine `Δ`-descent + `k`/`k₁` `sInf` framing
(`Delta_descent_lt_top`, `thm10_kneser_descent`, `erdos_880_thm10`). So the headline is **conditional on
two named hypotheses** — `Conjecture2` (open, exactly as in the paper) and `KneserDensityResidue` (the two
Kneser theorems, stripped of all bookkeeping) — and is otherwise axiom-clean
(`[propext, Classical.choice, Quot.sound]`, pinned in `AxiomGuard`). The density substrate toward
*proving* `KneserDensityResidue` is here too (`lowerDensity_*` API incl. `lowerDensity_ge_inv_of_AP`,
and the prime-modulus case of its density clause in `DensityKneser.lean`).

Source: N. Hegyvári, F. Hennecart, A. Plagne, *Answer to a question by Burr and Erdős on restricted
addition…*, Combin. Probab. Comput. 16 (2007) 747–756; Theorem 10 + proof p.8.
-/

namespace LeanGallery.Combinatorics.Erdos880

open Finset
open scoped BigOperators Topology

/-! ### Definitions: ordinary sumset, lower density, cofiniteness, and the functions `k`, `k₁`. -/

/-- The **ordinary `h`-fold sumset** `hA` (sums of `h` elements of `A`, *with repetition* — contrast
`restrictedSumset`, which forces distinctness). `B = hA` in the paper. -/
def sumset (A : Set ℕ) (h : ℕ) : Set ℕ :=
  {n | ∃ f : Fin h → ℕ, (∀ i, f i ∈ A) ∧ ∑ i, f i = n}

/-- **Composition of sumsets**: `j·(h·A) = (jh)·A`, i.e. `sumset (sumset A h) j = sumset A (j*h)`. The
paper's identification `jB = jhA` (`B = hA`): a sum of `j` elements each a sum of `h` elements of `A` is
a sum of `jh` elements of `A`. Kernel-pure; reindexes via `finProdFinEquiv : Fin j × Fin h ≃ Fin (j*h)`.
This is the bridge the cofinite descent `jhA ∼ jB₁` of Theorem 10 ultimately rests on. -/
lemma sumset_sumset (A : Set ℕ) (h j : ℕ) :
    sumset (sumset A h) j = sumset A (j * h) := by
  classical
  ext n
  constructor
  · rintro ⟨G, hG, hGsum⟩
    choose f hf hfsum using hG
    refine ⟨fun p => f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2, fun p => hf _ _, ?_⟩
    rw [← Equiv.sum_comp finProdFinEquiv
          (fun p => f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [hfsum]
    exact hGsum
  · rintro ⟨F, hF, hFsum⟩
    refine ⟨fun i => ∑ k : Fin h, F (finProdFinEquiv (i, k)),
      fun i => ⟨fun k => F (finProdFinEquiv (i, k)), fun k => hF _, rfl⟩, ?_⟩
    calc ∑ i : Fin j, ∑ k : Fin h, F (finProdFinEquiv (i, k))
        = ∑ q : Fin j × Fin h, F (finProdFinEquiv q) :=
          (Fintype.sum_prod_type (fun q => F (finProdFinEquiv q))).symm
      _ = ∑ p : Fin (j * h), F p := Equiv.sum_comp finProdFinEquiv F
      _ = n := hFsum

/-- `sumset B 0 = {0}` (the empty sum). -/
lemma sumset_zero (B : Set ℕ) : sumset B 0 = {0} := by
  ext n
  constructor
  · rintro ⟨f, _, rfl⟩; simp
  · rintro rfl; exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩

/-- **Minkowski recursion for the ordinary sumset.** `sumset B (j+1) = sumset B j ⊕ B`: a sum of `j+1`
elements of `B` is a sum of `j` of them plus one more. The bridge by which the residue set of `jB`
relates to the `j`-fold ℤ/gℤ sumset of the residue set of `B` (toward discharging clause (a) of
`KneserDensityResidue`). Kernel-pure. -/
lemma sumset_succ (B : Set ℕ) (j : ℕ) :
    sumset B (j + 1) = {n | ∃ a ∈ sumset B j, ∃ b ∈ B, a + b = n} := by
  ext n
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨∑ i : Fin j, f i.castSucc, ⟨fun i => f i.castSucc, fun i => hf _, rfl⟩,
      f (Fin.last j), hf _, ?_⟩
    rw [Fin.sum_univ_castSucc]
  · rintro ⟨a, ⟨g, hg, rfl⟩, b, hb, rfl⟩
    refine ⟨Fin.snoc g b, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]; exact hb
      · intro k; rw [Fin.snoc_castSucc]; exact hg k
    · rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_last, Fin.snoc_castSucc]


/-- The **lower asymptotic density** `d(A) = liminf_{x→∞} |{a ∈ A : 1 ≤ a ≤ x}| / x` of HHP07. -/
noncomputable def lowerDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (fun x : ℕ => ((A ∩ Set.Icc 1 x).ncard : ℝ) / x) Filter.atTop

/-- `S ∼ ℕ` (cofinite): all but finitely many naturals lie in `S`. -/
def Cofinite (S : Set ℕ) : Prop := {n : ℕ | n ∉ S}.Finite

/-- `kBounds h K`: every `A` with `hA ∼ ℕ` has some `k ≤ K` with `Δ(k×A)` finite. Equivalently
`max_{hA∼ℕ} min{k : Δ(k×A)<∞} ≤ K`. -/
def kBounds (h K : ℕ) : Prop :=
  ∀ A : Set ℕ, Cofinite (sumset A h) → ∃ k ≤ K, Delta (restrictedSumset A k) < ⊤

/-- HHP07's `k(h) = max_{hA∼ℕ} min{k : Δ(k×A) is finite}`, encoded as the least uniform bound. If
Conjecture 2 holds this is a genuine value; otherwise (vacuously) `0`. -/
noncomputable def kFun (h : ℕ) : ℕ := sInf {K | kBounds h K}

/-- `k₁Bounds β h K`: every `A` with `d(hA) ≥ β` has some `k ≤ K` with `Δ(k×A)` finite. -/
def k1Bounds (β : ℝ) (h K : ℕ) : Prop :=
  ∀ A : Set ℕ, β ≤ lowerDensity (sumset A h) → ∃ k ≤ K, Delta (restrictedSumset A k) < ⊤

/-- HHP07's `k₁(β, h) = max_{d(hA)≥β} min{k : Δ(k×A) is finite}`, encoded as the least uniform bound. -/
noncomputable def k1Fun (β : ℝ) (h : ℕ) : ℕ := sInf {K | k1Bounds β h K}

/-- **HHP07 Conjecture 2** (OPEN): `k(h)` is well-defined (finite) for every `h ≥ 1`, i.e. for each `h`
there is a uniform bound `K` working for all bases of order `h`. Known only for `h = 2` (`k(2) = 2`). -/
def Conjecture2 : Prop := ∀ h : ℕ, 1 ≤ h → ∃ K : ℕ, kBounds h K

/-! ### Lower asymptotic density — basic API (toward the density form of Kneser).

Elementary `liminf` facts about `lowerDensity`, all kernel-pure. The density form of Kneser (the part
of `thm10_kneser_descent` that produces `g, B₁`) needs `d` to be monotone under `⊆` (`d B₁ ≥ d B`) and
bounded — these lemmas furnish exactly that. mathlib has no `Set ℕ`-level lower-density API. -/

open Filter in
/-- Each density quotient `|A∩[1,x]|/x` is `≤ 1` (since `A∩[1,x] ⊆ [1,x]`, of size `x`). -/
lemma lowerDensity_term_le_one (A : Set ℕ) {x : ℕ} (hx : 1 ≤ x) :
    ((A ∩ Set.Icc 1 x).ncard : ℝ) / x ≤ 1 := by
  rw [div_le_one (by exact_mod_cast hx)]
  have hcard : (Set.Icc 1 x).ncard = x := by simp
  calc ((A ∩ Set.Icc 1 x).ncard : ℝ)
      ≤ ((Set.Icc 1 x).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 x)
    _ = x := by rw [hcard]

open Filter in
/-- `0 ≤ d(A)`: lower asymptotic density is nonnegative. -/
lemma lowerDensity_nonneg (A : Set ℕ) : 0 ≤ lowerDensity A := by
  unfold lowerDensity
  refine le_liminf_of_le ?_ ?_
  · exact isCoboundedUnder_ge_of_eventually_le atTop (x := 1)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with x hx using lowerDensity_term_le_one A hx)
  · filter_upwards with x
    show (0:ℝ) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x:ℝ)
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

open Filter in
/-- **`d` is monotone under `⊆`**: `A ⊆ B ⟹ d(A) ≤ d(B)`. This is the property the density form of
Kneser invokes (`d B₁ ≥ d B = β` once `B ⊆ B₁`). -/
lemma lowerDensity_mono {A B : Set ℕ} (hAB : A ⊆ B) : lowerDensity A ≤ lowerDensity B := by
  unfold lowerDensity
  apply Filter.liminf_le_liminf
  · filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    have hsub : A ∩ Set.Icc 1 x ⊆ B ∩ Set.Icc 1 x := Set.inter_subset_inter_left _ hAB
    have hfin : (B ∩ Set.Icc 1 x).Finite := (Set.finite_Icc 1 x).subset Set.inter_subset_right
    have hnum : ((A ∩ Set.Icc 1 x).ncard : ℝ) ≤ ((B ∩ Set.Icc 1 x).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hx)).mpr hnum
  · refine isBoundedUnder_of_eventually_ge (a := 0) ?_
    filter_upwards with x
    show (0:ℝ) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x:ℝ)
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact isCoboundedUnder_ge_of_eventually_le atTop (x := 1)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with x hx using lowerDensity_term_le_one B hx)

open Filter in
/-- The density quotients of any set are cobounded below (`≤ 1`). -/
private lemma lowerDensity_term_isCobounded (A : Set ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop (fun x => ((A ∩ Set.Icc 1 x).ncard : ℝ) / x) :=
  isCoboundedUnder_ge_of_eventually_le atTop (x := 1)
    (by filter_upwards [Filter.eventually_ge_atTop 1] with x hx using lowerDensity_term_le_one A hx)

open Filter in
/-- The density quotients of any set are bounded below (`≥ 0`). -/
private lemma lowerDensity_term_isBounded (A : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun x => ((A ∩ Set.Icc 1 x).ncard : ℝ) / x) := by
  refine isBoundedUnder_of_eventually_ge (a := 0) ?_
  filter_upwards with x
  show (0:ℝ) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x:ℝ)
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

open Filter in
/-- **`d` is invariant under a finite enlargement**: `A ⊆ B` with `B ∖ A` finite ⟹ `d(A) = d(B)`.
This is the `jB₁ ∼ jB ⟹ d(jB₁) = d(jB)` step of the density-Kneser argument (the finite clause
`jB₁ ∖ jB` finite). Proof: `≤` is monotonicity; `≥` is the `ε`-squeeze `|B∩[1,x]| ≤ |A∩[1,x]| + |B∖A|`
with `|B∖A|/x → 0`, via `liminf_add_const`. -/
lemma lowerDensity_congr_of_finite_diff {A B : Set ℕ} (hAB : A ⊆ B) (hfin : (B \ A).Finite) :
    lowerDensity A = lowerDensity B := by
  refine le_antisymm (lowerDensity_mono hAB) ?_
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  set C := (B \ A).ncard with hC
  have hCx : ∀ᶠ x : ℕ in atTop, (C:ℝ)/x ≤ ε :=
    (tendsto_const_div_atTop_nhds_zero_nat (C:ℝ)).eventually_le_const hε
  have hle : ∀ᶠ x : ℕ in atTop,
      ((B ∩ Set.Icc 1 x).ncard : ℝ) / x ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) / x + ε := by
    filter_upwards [hCx, Filter.eventually_ge_atTop 1] with x hCxx hx
    have hxpos : (0:ℝ) < x := by exact_mod_cast hx
    have hsub : B ∩ Set.Icc 1 x ⊆ (A ∩ Set.Icc 1 x) ∪ (B \ A) := by
      intro n hn
      rcases em (n ∈ A) with hnA | hnA
      · exact Or.inl ⟨hnA, hn.2⟩
      · exact Or.inr ⟨hn.1, hnA⟩
    have hfin2 : ((A ∩ Set.Icc 1 x) ∪ (B \ A)).Finite :=
      ((Set.finite_Icc 1 x).subset Set.inter_subset_right).union hfin
    have hcard : (B ∩ Set.Icc 1 x).ncard ≤ (A ∩ Set.Icc 1 x).ncard + C :=
      le_trans (Set.ncard_le_ncard hsub hfin2) (Set.ncard_union_le _ _)
    have hnum : ((B ∩ Set.Icc 1 x).ncard : ℝ) ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) + C := by
      exact_mod_cast hcard
    calc ((B ∩ Set.Icc 1 x).ncard : ℝ) / x
        ≤ (((A ∩ Set.Icc 1 x).ncard : ℝ) + C) / x := by gcongr
      _ = ((A ∩ Set.Icc 1 x).ncard : ℝ) / x + C / x := by ring
      _ ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) / x + ε := by linarith [hCxx]
  have hv : IsCoboundedUnder (· ≥ ·) atTop
      (fun x => ((A ∩ Set.Icc 1 x).ncard : ℝ) / x + ε) :=
    isCoboundedUnder_ge_of_eventually_le atTop (x := 1 + ε)
      (by filter_upwards [Filter.eventually_ge_atTop 1] with x hx
          have := lowerDensity_term_le_one A hx; linarith)
  unfold lowerDensity
  calc Filter.liminf (fun x => ((B ∩ Set.Icc 1 x).ncard : ℝ) / x) atTop
      ≤ Filter.liminf (fun x => ((A ∩ Set.Icc 1 x).ncard : ℝ) / x + ε) atTop :=
        Filter.liminf_le_liminf hle (lowerDensity_term_isBounded B) hv
   _ = Filter.liminf (fun x => ((A ∩ Set.Icc 1 x).ncard : ℝ) / x) atTop + ε :=
        liminf_add_const atTop _ ε (lowerDensity_term_isCobounded A) (lowerDensity_term_isBounded A)

open Filter in
/-- `d(A) ≤ 1`. -/
lemma lowerDensity_le_one (A : Set ℕ) : lowerDensity A ≤ 1 := by
  unfold lowerDensity
  refine liminf_le_of_frequently_le ?_ (lowerDensity_term_isBounded A)
  exact ((Filter.eventually_ge_atTop 1).mono (fun x hx => lowerDensity_term_le_one A hx)).frequently

open Filter in
/-- `d(ℕ) = 1`: the full set has density one. -/
lemma lowerDensity_univ : lowerDensity (Set.univ : Set ℕ) = 1 := by
  unfold lowerDensity
  have heq : ∀ᶠ x : ℕ in atTop, ((Set.univ ∩ Set.Icc 1 x).ncard : ℝ) / x = 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with x hx
    rw [Set.univ_inter]
    have hc : (Set.Icc 1 x).ncard = x := by simp
    rw [hc, div_self (by exact_mod_cast (by omega : x ≠ 0))]
  rw [Filter.liminf_congr heq]; simp

/-- **`S ∼ ℕ ⟹ d(S) = 1`**: a cofinite set has density one. Bridges the `∼ ℕ` (cofinite) hypotheses of
`k(h)`/`kBounds` to the density framework of `k₁`/Theorem 10. -/
lemma lowerDensity_eq_one_of_cofinite {S : Set ℕ} (h : Cofinite S) : lowerDensity S = 1 := by
  have hdiff : ((Set.univ : Set ℕ) \ S).Finite := by
    have hset : (Set.univ \ S) = {n | n ∉ S} := by ext n; simp
    rw [hset]; exact h
  rw [lowerDensity_congr_of_finite_diff (Set.subset_univ S) hdiff, lowerDensity_univ]

open Filter in
/-- **Density of a set containing an arithmetic progression**: if `B` contains the full AP
`{b + n·g : n ∈ ℕ}` with common difference `g ≥ 1`, then `1/g ≤ d(B)`. (A `g`-periodic set is a union of
`≥ 1` residue classes mod `g`, the smallest having density `1/g`.) Foundational for proving Kneser's
density theorem: the periodic superset `B₁` of the density argument satisfies `d(B₁) ≥ 1/g`. Kernel-pure.

Proof: for `x ≥ b+g`, the `M := ⌊(x−b)/g⌋` points `b+g, b+2g, …, b+Mg` are distinct, lie in `B ∩ [1,x]`,
so `|B∩[1,x]| ≥ M`; and `M/x → 1/g` (squeeze `(x−b)/g − 1 < M ≤ (x−b)/g`, `÷x`), whence
`d(B) = liminf|B∩[1,x]|/x ≥ liminf M/x = 1/g`. -/
lemma lowerDensity_ge_inv_of_AP {B : Set ℕ} {b g : ℕ} (hg : 1 ≤ g)
    (hAP : ∀ n : ℕ, b + n * g ∈ B) :
    1 / (g : ℝ) ≤ lowerDensity B := by
  classical
  have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  -- (1) count lower bound: for x ≥ b+g, `(x-b)/g ≤ |B ∩ [1,x]|`.
  have hcount : ∀ x : ℕ, b + g ≤ x → (x - b) / g ≤ (B ∩ Set.Icc 1 x).ncard := by
    intro x hx
    set M := (x - b) / g with hM
    have hinj : Function.Injective (fun n => b + (n + 1) * g) := by
      intro a c hac
      simp only [add_right_inj] at hac
      have := Nat.eq_of_mul_eq_mul_right (show 0 < g by omega) hac
      omega
    set S : Finset ℕ := (Finset.range M).image (fun n => b + (n + 1) * g) with hS
    have hScard : S.card = M := by
      rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hMg : M * g ≤ x - b := Nat.div_mul_le_self (x - b) g
    have hsub : ↑S ⊆ B ∩ Set.Icc 1 x := by
      intro y hy
      rw [hS, Finset.coe_image, Set.mem_image] at hy
      obtain ⟨n, hn, rfl⟩ := hy
      rw [Finset.coe_range, Set.mem_Iio] at hn
      have hng : (n + 1) * g ≤ M * g := Nat.mul_le_mul_right g (by omega)
      refine ⟨hAP (n + 1), ?_, ?_⟩
      · have : 1 ≤ (n + 1) * g := Nat.one_le_iff_ne_zero.mpr (by positivity)
        omega
      · omega
    have hfin : (B ∩ Set.Icc 1 x).Finite := (Set.finite_Icc 1 x).subset Set.inter_subset_right
    calc (x - b) / g = S.card := hScard.symm
      _ = (↑S : Set ℕ).ncard := (Set.ncard_coe_finset S).symm
      _ ≤ (B ∩ Set.Icc 1 x).ncard := Set.ncard_le_ncard hsub hfin
  -- (2) the lower sequence `M_x/x → 1/g` (squeeze between `w x − 1/x` and `w x`, where `w x = (x−b)/(g·x)`).
  set lo : ℕ → ℝ := fun x => (((x - b) / g : ℕ) : ℝ) / (x : ℝ) with hlo
  set w : ℕ → ℝ := fun x => (1 / (g : ℝ)) * (1 - (b : ℝ) / (x : ℝ)) with hw
  have hwtend : Tendsto w atTop (𝓝 (1 / (g : ℝ))) := by
    have hb : Tendsto (fun x : ℕ => (b : ℝ) / (x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (b : ℝ)
    rw [hw]
    have : Tendsto (fun x : ℕ => (1 / (g : ℝ)) * (1 - (b : ℝ) / (x : ℝ))) atTop
        (𝓝 ((1 / (g : ℝ)) * (1 - 0))) :=
      Tendsto.const_mul _ (tendsto_const_nhds.sub hb)
    simpa using this
  have hutend : Tendsto (fun x => w x - 1 / (x : ℝ)) atTop (𝓝 (1 / (g : ℝ))) := by
    have h1x : Tendsto (fun x : ℕ => (1 : ℝ) / (x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
    simpa using hwtend.sub h1x
  have hlotend : Tendsto lo atTop (𝓝 (1 / (g : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hutend hwtend ?_ ?_
    · -- lower:  w x − 1/x ≤ M_x/x.
      filter_upwards [eventually_ge_atTop (b + g), eventually_gt_atTop 0] with x hx hx0
      have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
      have hwform : w x = (((x : ℝ) - b) / (g : ℝ)) / (x : ℝ) := by
        rw [hw]; field_simp
      have hmod : g * ((x - b) / g) + (x - b) % g = x - b := Nat.div_add_mod (x - b) g
      have hmlt : (x - b) % g < g := Nat.mod_lt _ (by omega)
      have hexp : g * ((x - b) / g + 1) = g * ((x - b) / g) + g := by ring
      have hlt : x - b < ((x - b) / g + 1) * g := by rw [mul_comm]; rw [hexp]; omega
      have hltR : (x : ℝ) - b < ((((x - b) / g : ℕ) : ℝ) + 1) * (g : ℝ) := by
        have h0 : ((x - b : ℕ) : ℝ) < ((((x - b) / g : ℕ) : ℝ) + 1) * (g : ℝ) := by exact_mod_cast hlt
        rwa [Nat.cast_sub (by omega : b ≤ x)] at h0
      rw [hwform, hlo, div_sub_div_same, div_le_div_iff_of_pos_right hxr, sub_le_iff_le_add,
        div_le_iff₀ hg0]
      exact le_of_lt hltR
    · -- upper:  M_x/x ≤ w x.
      filter_upwards [eventually_ge_atTop (b + g), eventually_gt_atTop 0] with x hx hx0
      have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
      have hwform : w x = (((x : ℝ) - b) / (g : ℝ)) / (x : ℝ) := by
        rw [hw]; field_simp
      have hMg : (x - b) / g * g ≤ x - b := Nat.div_mul_le_self (x - b) g
      have hMgR : (((x - b) / g : ℕ) : ℝ) * (g : ℝ) ≤ (x : ℝ) - b := by
        have h0 : (((x - b) / g : ℕ) : ℝ) * (g : ℝ) ≤ ((x - b : ℕ) : ℝ) := by exact_mod_cast hMg
        rwa [Nat.cast_sub (by omega : b ≤ x)] at h0
      rw [hlo, hwform, div_le_div_iff_of_pos_right hxr, le_div_iff₀ hg0]
      exact hMgR
  -- (3) combine: `1/g = liminf lo ≤ liminf (density quotient) = d(B)`.
  have hcomp : ∀ᶠ x : ℕ in atTop, lo x ≤ ((B ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) := by
    filter_upwards [eventually_ge_atTop (b + g), eventually_gt_atTop 0] with x hx hx0
    have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
    rw [hlo, div_le_div_iff_of_pos_right hxr]
    exact_mod_cast hcount x hx
  have hlo_bdd : IsBoundedUnder (· ≥ ·) atTop lo :=
    isBoundedUnder_of_eventually_ge (a := 0) (by
      filter_upwards with x; rw [hlo]; positivity)
  calc 1 / (g : ℝ) = Filter.liminf lo atTop := hlotend.liminf_eq.symm
    _ ≤ lowerDensity B :=
        Filter.liminf_le_liminf hcomp hlo_bdd (lowerDensity_term_isCobounded B)

/-- A `g`-**periodic** set (`g + B ⊆ B`, i.e. `x ∈ B ⟹ x + g ∈ B`) containing `b` contains the full
arithmetic progression `{b + n·g : n ∈ ℕ}`. Elementary induction. -/
lemma mem_of_periodic {B : Set ℕ} {b g : ℕ} (hper : ∀ x ∈ B, x + g ∈ B) (hb : b ∈ B) :
    ∀ n : ℕ, b + n * g ∈ B := by
  intro n
  induction n with
  | zero => simpa using hb
  | succ k ih =>
    have hstep : b + k * g + g ∈ B := hper _ ih
    have heq : b + (k + 1) * g = b + k * g + g := by ring
    rw [heq]; exact hstep

/-- **A `g`-periodic set has density `≥ 1/g`** (`g + B ⊆ B`, `b ∈ B`, `g ≥ 1`). Combines
`mem_of_periodic` with `lowerDensity_ge_inv_of_AP`. This is the form the density-Kneser argument uses:
the periodic superset `B₁` (the `g + B₁ ⊆ B₁` clause of Kneser's density theorem) has `d(B₁) ≥ 1/g`. -/
lemma lowerDensity_ge_inv_of_periodic {B : Set ℕ} {b g : ℕ} (hg : 1 ≤ g)
    (hper : ∀ x ∈ B, x + g ∈ B) (hb : b ∈ B) :
    1 / (g : ℝ) ≤ lowerDensity B :=
  lowerDensity_ge_inv_of_AP hg (mem_of_periodic hper hb)

open Filter in
/-- **The lower density of a single residue class is exactly `1/g`** (`g ≥ 1`, `r < g`):
`d({n | n % g = r}) = 1/g`. The `≥` is `lowerDensity_ge_inv_of_AP` (the class contains the AP `{r+n·g}`);
the `≤` bounds the count `|class ∩ [1,x]| ≤ x/g + 1` (inject `n ↦ n/g`), giving `f x ≤ 1/g + 1/x → 1/g`.
A `g`-periodic set is a finite-difference of a union of such classes, so this is the atomic case of the
exact periodic-set density that reduces density-Kneser to finite Kneser (Cauchy–Davenport in `ℤ/gℤ`). -/
lemma lowerDensity_residueClass {g r : ℕ} (hg : 1 ≤ g) (hr : r < g) :
    lowerDensity {n : ℕ | n % g = r} = 1 / (g : ℝ) := by
  classical
  set cls : Set ℕ := {n : ℕ | n % g = r} with hcls
  have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hgne : (g : ℝ) ≠ 0 := ne_of_gt hg0
  -- ≥ : the class contains the AP {r + n·g}.
  have hge : 1 / (g : ℝ) ≤ lowerDensity cls := by
    refine lowerDensity_ge_inv_of_AP (b := r) hg (fun n => ?_)
    show (r + n * g) % g = r
    rw [Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hr
  -- count bound |cls ∩ [1,x]| ≤ x/g + 1.
  have hub : ∀ x : ℕ, (cls ∩ Set.Icc 1 x).ncard ≤ x / g + 1 := by
    intro x
    have hsub : cls ∩ Set.Icc 1 x ⊆ ↑((Finset.range (x / g + 1)).image (fun k => r + k * g)) := by
      rintro n ⟨hncls, _, hnx⟩
      have hnr : n % g = r := hncls
      have hdiv : g * (n / g) + n % g = n := Nat.div_add_mod n g
      have hcomm : g * (n / g) = (n / g) * g := Nat.mul_comm _ _
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨n / g, ?_, ?_⟩
      · rw [Finset.mem_range]; have hdd : n / g ≤ x / g := Nat.div_le_div_right hnx; omega
      · omega
    calc (cls ∩ Set.Icc 1 x).ncard
        ≤ ((Finset.range (x / g + 1)).image (fun k => r + k * g)).card := by
          rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ ≤ (Finset.range (x / g + 1)).card := Finset.card_image_le
      _ = x / g + 1 := Finset.card_range _
  -- ≤ : f x ≤ 1/g + 1/x → 1/g.
  have hle : lowerDensity cls ≤ 1 / (g : ℝ) := by
    have hbound : ∀ᶠ x : ℕ in atTop,
        ((cls ∩ Set.Icc 1 x).ncard : ℝ) / x ≤ 1 / (g : ℝ) + 1 / (x : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with x hx0
      have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
      have hdivle : ((x / g : ℕ) : ℝ) ≤ (x : ℝ) / g := by
        rw [le_div_iff₀ hg0]
        calc ((x / g : ℕ) : ℝ) * g = (((x / g) * g : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (x : ℝ) := by exact_mod_cast Nat.div_mul_le_self x g
      have hcount : ((cls ∩ Set.Icc 1 x).ncard : ℝ) ≤ (x : ℝ) / g + 1 := by
        have h0 : ((cls ∩ Set.Icc 1 x).ncard : ℝ) ≤ (((x / g + 1 : ℕ)) : ℝ) := by exact_mod_cast hub x
        push_cast at h0; linarith
      have hfx := (div_le_div_iff_of_pos_right hxr).mpr hcount
      have heq : ((x : ℝ) / g + 1) / x = 1 / (g : ℝ) + 1 / (x : ℝ) := by
        field_simp
      rwa [heq] at hfx
    have htend : Tendsto (fun x : ℕ => 1 / (g : ℝ) + 1 / (x : ℝ)) atTop (𝓝 (1 / (g : ℝ))) := by
      have h0 : Tendsto (fun x : ℕ => (1 : ℝ) / (x : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
      simpa using tendsto_const_nhds.add h0
    have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (fun x : ℕ => 1 / (g : ℝ) + 1 / (x : ℝ)) :=
      isCoboundedUnder_ge_of_eventually_le atTop (x := 1 / (g : ℝ) + 1)
        (by filter_upwards [eventually_ge_atTop 1] with x hx
            have : (1 : ℝ) / (x : ℝ) ≤ 1 := by
              rw [div_le_one (by exact_mod_cast (by omega : 0 < x))]; exact_mod_cast hx
            linarith)
    unfold lowerDensity
    refine le_trans (Filter.liminf_le_liminf hbound (lowerDensity_term_isBounded cls) hcobdd) ?_
    exact le_of_eq htend.liminf_eq
  linarith [hge, hle]

/-! ### Multi-class periodic density: `d({n | n%g ∈ R}) = |R|/g` and the periodic-set density.

Generalizes `lowerDensity_residueClass` (single class) to a union of `|R|` residue classes, and then to
any `g`-periodic set. This is the *exact* density of the periodic supersets `B₁`, `jB₁` of Kneser's
density theorem — the bridge that turns the density-Kneser clause `d(jB₁) ≥ j·d(B₁) − (j−1)/g` into the
finite ℤ/gℤ cardinality inequality `|jR| ≥ j|R| − (j−1)` on residue sets. Kernel-pure. -/

/-- **Lower count bound for a union of residue classes.** With `R ⊆ range g` (residues) and `x ≥ g`, the
set `{n | n%g ∈ R}` meets `[1,x]` in `≥ |R|·⌊(x−g)/g⌋` points: embed `R × range ⌊(x−g)/g⌋` injectively
via `(r,n) ↦ r + (n+1)·g`. -/
lemma unionResidues_count_ge {g : ℕ} (hg : 1 ≤ g) {R : Finset ℕ} (hR : R ⊆ Finset.range g)
    {x : ℕ} (hx : g ≤ x) :
    R.card * ((x - g) / g) ≤ ({n : ℕ | n % g ∈ R} ∩ Set.Icc 1 x).ncard := by
  classical
  set M := (x - g) / g with hM
  have hRlt : ∀ r ∈ R, r < g := fun r hr => Finset.mem_range.mp (hR hr)
  set S : Finset ℕ := (R ×ˢ Finset.range M).image (fun p => p.1 + (p.2 + 1) * g) with hS
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 + (p.2 + 1) * g)
      (↑(R ×ˢ Finset.range M) : Set (ℕ × ℕ)) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp hq
    dsimp only at hpq
    have hpr : p.1 < g := hRlt _ hp.1
    have hqr : q.1 < g := hRlt _ hq.1
    have hmod : (p.1 + (p.2 + 1) * g) % g = (q.1 + (q.2 + 1) * g) % g := by rw [hpq]
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpr,
      Nat.mod_eq_of_lt hqr] at hmod
    have h2 : (p.2 + 1) * g = (q.2 + 1) * g := by omega
    have h3 : p.2 = q.2 := by
      have := Nat.eq_of_mul_eq_mul_right (show 0 < g by omega) h2; omega
    exact Prod.ext hmod h3
  have hScard : S.card = R.card * M := by
    rw [hS, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  have hMg : M * g ≤ x - g := Nat.div_mul_le_self (x - g) g
  have hsub : ↑S ⊆ {n : ℕ | n % g ∈ R} ∩ Set.Icc 1 x := by
    intro y hy
    rw [hS, Finset.coe_image, Set.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
    have hpr : p.1 < g := hRlt _ hp.1
    have hng : (p.2 + 1) * g ≤ M * g := Nat.mul_le_mul_right g (by omega)
    refine ⟨?_, ?_, ?_⟩
    · show (p.1 + (p.2 + 1) * g) % g ∈ R
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpr]; exact hp.1
    · have : 1 ≤ (p.2 + 1) * g := Nat.one_le_iff_ne_zero.mpr (by positivity)
      show 1 ≤ p.1 + (p.2 + 1) * g; omega
    · show p.1 + (p.2 + 1) * g ≤ x; omega
  have hfin : ({n : ℕ | n % g ∈ R} ∩ Set.Icc 1 x).Finite :=
    (Set.finite_Icc 1 x).subset Set.inter_subset_right
  calc R.card * ((x - g) / g) = S.card := hScard.symm
    _ = (↑S : Set ℕ).ncard := (Set.ncard_coe_finset S).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

/-- **Upper count bound for a union of residue classes.** `{n | n%g ∈ R}` meets `[1,x]` in
`≤ |R|·(⌊x/g⌋+1)` points: every such `n` is `(n%g) + (n/g)·g` with `n%g ∈ R`, `n/g ≤ x/g`. -/
lemma unionResidues_count_le {g : ℕ} {R : Finset ℕ} {x : ℕ} :
    ({n : ℕ | n % g ∈ R} ∩ Set.Icc 1 x).ncard ≤ R.card * (x / g + 1) := by
  classical
  have hsub : {n : ℕ | n % g ∈ R} ∩ Set.Icc 1 x ⊆
      ↑((R ×ˢ Finset.range (x / g + 1)).image (fun p : ℕ × ℕ => p.1 + p.2 * g)) := by
    rintro n ⟨hncls, _, hnx⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(n % g, n / g), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_range]
      exact ⟨hncls, by have hdd : n / g ≤ x / g := Nat.div_le_div_right hnx; omega⟩
    · show n % g + n / g * g = n
      have hdiv : g * (n / g) + n % g = n := Nat.div_add_mod n g
      have hcomm : g * (n / g) = n / g * g := Nat.mul_comm _ _
      omega
  calc ({n : ℕ | n % g ∈ R} ∩ Set.Icc 1 x).ncard
      ≤ ((R ×ˢ Finset.range (x / g + 1)).image (fun p : ℕ × ℕ => p.1 + p.2 * g)).card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ (R ×ˢ Finset.range (x / g + 1)).card := Finset.card_image_le
    _ = R.card * (x / g + 1) := by rw [Finset.card_product, Finset.card_range]

open Filter in
/-- **The lower density of a union of residue classes is exactly `|R|/g`** (`g ≥ 1`, `R ⊆ range g`):
`d({n | n%g ∈ R}) = |R|/g`. Squeeze the count `|R|·⌊(x−g)/g⌋ ≤ |·∩[1,x]| ≤ |R|·(⌊x/g⌋+1)` between two
envelopes both `→ |R|/g`. Generalizes `lowerDensity_residueClass` (single class) to the union — the exact
periodic-set density that turns density-Kneser's clause into a finite ℤ/gℤ statement on residue sets. -/
lemma lowerDensity_unionResidues {g : ℕ} (hg : 1 ≤ g) {R : Finset ℕ} (hR : R ⊆ Finset.range g) :
    lowerDensity {n : ℕ | n % g ∈ R} = (R.card : ℝ) / (g : ℝ) := by
  classical
  set U : Set ℕ := {n : ℕ | n % g ∈ R} with hU
  set m : ℕ := R.card with hm
  have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hgne : (g : ℝ) ≠ 0 := ne_of_gt hg0
  -- envelopes:  Llo x = (m/g)(1 − 2g/x),  Lhi x = (m/g)(1 + g/x),  both → m/g.
  have hLlo : Tendsto (fun x : ℕ => ((m : ℝ) / g) * (1 - (2 * g) / (x : ℝ))) atTop
      (𝓝 ((m : ℝ) / g)) := by
    have h0 : Tendsto (fun x : ℕ => (2 * g : ℝ) / (x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (2 * g : ℝ)
    have : Tendsto (fun x : ℕ => ((m : ℝ) / g) * (1 - (2 * g) / (x : ℝ))) atTop
        (𝓝 (((m : ℝ) / g) * (1 - 0))) := Tendsto.const_mul _ (tendsto_const_nhds.sub h0)
    simpa using this
  have hLhi : Tendsto (fun x : ℕ => ((m : ℝ) / g) * (1 + (g : ℝ) / (x : ℝ))) atTop
      (𝓝 ((m : ℝ) / g)) := by
    have h0 : Tendsto (fun x : ℕ => (g : ℝ) / (x : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (g : ℝ)
    have : Tendsto (fun x : ℕ => ((m : ℝ) / g) * (1 + (g : ℝ) / (x : ℝ))) atTop
        (𝓝 (((m : ℝ) / g) * (1 + 0))) := Tendsto.const_mul _ (tendsto_const_nhds.add h0)
    simpa using this
  -- the count quotient tends to m/g.
  have hmain : Tendsto (fun x : ℕ => ((U ∩ Set.Icc 1 x).ncard : ℝ) / x) atTop (𝓝 ((m : ℝ) / g)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLlo hLhi ?_ ?_
    · -- lower:  Llo x ≤ count/x   (for x ≥ 2g)
      filter_upwards [eventually_ge_atTop (2 * g), eventually_gt_atTop 0] with x hx hx0
      have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
      have hxne : (x : ℝ) ≠ 0 := ne_of_gt hxr
      set c := (U ∩ Set.Icc 1 x).ncard with hc
      have hge := unionResidues_count_ge hg hR (x := x) (by omega)
      -- (x:ℝ) − 2g ≤ g·⌊(x−g)/g⌋
      have hmod : g * ((x - g) / g) + (x - g) % g = x - g := Nat.div_add_mod (x - g) g
      have hmlt : (x - g) % g < g := Nat.mod_lt _ (by omega)
      have hxle : x ≤ g * ((x - g) / g) + 2 * g := by omega
      have hcast : (x : ℝ) - 2 * g ≤ (g : ℝ) * (((x - g) / g : ℕ) : ℝ) := by
        have h : ((x : ℕ) : ℝ) ≤ (g : ℝ) * (((x - g) / g : ℕ) : ℝ) + 2 * g := by exact_mod_cast hxle
        linarith
      have hfinal : (m : ℝ) * ((x : ℝ) - 2 * g) ≤ (g : ℝ) * (c : ℝ) := by
        have hmM : (m : ℝ) * (((x - g) / g : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hge
        calc (m : ℝ) * ((x : ℝ) - 2 * g)
            ≤ (m : ℝ) * ((g : ℝ) * (((x - g) / g : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hcast (by positivity)
          _ = (g : ℝ) * ((m : ℝ) * (((x - g) / g : ℕ) : ℝ)) := by ring
          _ ≤ (g : ℝ) * (c : ℝ) := by gcongr
      -- turn into the division inequality
      rw [le_div_iff₀ hxr]
      calc ((m : ℝ) / g) * (1 - (2 * g) / (x : ℝ)) * x
          = (m : ℝ) * ((x : ℝ) - 2 * g) / g := by field_simp
        _ ≤ (c : ℝ) := by rw [div_le_iff₀ hg0]; linarith [hfinal]
    · -- upper:  count/x ≤ Lhi x
      filter_upwards [eventually_gt_atTop 0] with x hx0
      have hxr : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
      have hxne : (x : ℝ) ≠ 0 := ne_of_gt hxr
      set c := (U ∩ Set.Icc 1 x).ncard with hc
      have hle := unionResidues_count_le (g := g) (R := R) (x := x)
      have hxg : ((x / g : ℕ) : ℝ) ≤ (x : ℝ) / g := Nat.cast_div_le
      have hub : (c : ℝ) ≤ (m : ℝ) * ((x : ℝ) / g + 1) := by
        calc (c : ℝ) ≤ ((m * (x / g + 1) : ℕ) : ℝ) := by exact_mod_cast hle
          _ = (m : ℝ) * (((x / g : ℕ) : ℝ) + 1) := by push_cast; ring
          _ ≤ (m : ℝ) * ((x : ℝ) / g + 1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      rw [div_le_iff₀ hxr]
      calc (c : ℝ) ≤ (m : ℝ) * ((x : ℝ) / g + 1) := hub
        _ = ((m : ℝ) / g) * (1 + (g : ℝ) / (x : ℝ)) * x := by field_simp
  unfold lowerDensity
  rw [hmain.liminf_eq]

open Classical in
/-- **The lower density of a `g`-periodic set is exactly `|R|/g`**, where `R ⊆ ℤ/gℤ` is the set of
residues it occupies (`g ≥ 1`, `g + B ⊆ B`). A periodic `B` differs from the union of its residue classes
`⋃_{r∈R} class_r` by a *finite* set (each class is eventually-full by `mem_of_periodic`), so
`lowerDensity_congr_of_finite_diff` reduces it to `lowerDensity_unionResidues`. This is the EXACT density
of the periodic supersets `B₁`, `jB₁` of Kneser's density theorem — turning the density-Kneser clause
`d(jB₁) ≥ j·d(B₁) − (j−1)/g` into the finite ℤ/gℤ inequality `|jR| ≥ j|R| − (j−1)` on residue sets. -/
lemma lowerDensity_periodic {B : Set ℕ} {g : ℕ} (hg : 1 ≤ g) (hper : ∀ x ∈ B, x + g ∈ B) :
    lowerDensity B
      = (((Finset.range g).filter (fun r => ∃ n ∈ B, n % g = r)).card : ℝ) / (g : ℝ) := by
  classical
  set R := (Finset.range g).filter (fun r => ∃ n ∈ B, n % g = r) with hRdef
  have hRsub : R ⊆ Finset.range g := Finset.filter_subset _ _
  set U : Set ℕ := {n : ℕ | n % g ∈ R} with hU
  -- B ⊆ U
  have hBU : B ⊆ U := by
    intro n hn
    show n % g ∈ R
    rw [hRdef, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (by omega), n, hn, rfl⟩
  -- residue witnesses
  set w : ℕ → ℕ := fun r => if h : ∃ n, n ∈ B ∧ n % g = r then h.choose else 0 with hw
  have hwspec : ∀ r, (∃ n, n ∈ B ∧ n % g = r) → w r ∈ B ∧ w r % g = r := by
    intro r hex
    have hwr : w r = hex.choose := by rw [hw]; exact dite_eq_left hex
    rw [hwr]; exact hex.choose_spec
  set N := R.sup w with hN
  -- U \ B is contained in the finite set [0, N)
  have hdiff : U \ B ⊆ Set.Iio N := by
    intro m hm
    obtain ⟨hmU, hmB⟩ := hm
    have hrR : m % g ∈ R := hmU
    have hex : ∃ n, n ∈ B ∧ n % g = m % g := by
      rw [hRdef, Finset.mem_filter] at hrR; obtain ⟨n, hnB, hn⟩ := hrR.2; exact ⟨n, hnB, hn⟩
    obtain ⟨hwB, hwr⟩ := hwspec _ hex
    have hlt : m < w (m % g) := by
      by_contra hge
      rw [Nat.not_lt] at hge
      have hmodeq : w (m % g) ≡ m [MOD g] := hwr
      have hdvd : g ∣ m - w (m % g) := (Nat.modEq_iff_dvd' hge).mp hmodeq
      obtain ⟨k, hk⟩ := hdvd
      have hk2 : m - w (m % g) = k * g := by rw [hk, Nat.mul_comm]
      have hmeq : m = w (m % g) + k * g := by omega
      have hmem : w (m % g) + k * g ∈ B := mem_of_periodic hper hwB k
      rw [← hmeq] at hmem; exact hmB hmem
    exact lt_of_lt_of_le hlt (Finset.le_sup hrR)
  have hfin : (U \ B).Finite := (Set.finite_Iio N).subset hdiff
  rw [lowerDensity_congr_of_finite_diff hBU hfin, hU, lowerDensity_unionResidues hg hRsub]

/-- The `j`-fold sumset of a `g`-**periodic** set is `g`-periodic (`j ≥ 1`): add `g` to a single
summand. So `jB₁` inherits the `g + B₁ ⊆ B₁` structure (hence `d(jB₁) ≥ 1/g`) used in the density
argument and matching the paper's `jB₁ + H = jB₁`. -/
lemma sumset_periodic {B : Set ℕ} {g j : ℕ} (hj : 1 ≤ j) (hper : ∀ x ∈ B, x + g ∈ B) :
    ∀ x ∈ sumset B j, x + g ∈ sumset B j := by
  classical
  rintro x ⟨f, hf, rfl⟩
  obtain ⟨i₀⟩ : Nonempty (Fin j) := ⟨⟨0, by omega⟩⟩
  refine ⟨Function.update f i₀ (f i₀ + g), ?_, ?_⟩
  · intro i
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [Function.update_self]; exact hper _ (hf i)
    · rw [Function.update_of_ne hi]; exact hf i
  · rw [Finset.sum_update_of_mem (Finset.mem_univ i₀),
      Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ i₀) f]
    ring

open Classical in
/-- **The density-Kneser clause reduces to a finite residue-cardinality inequality.** For a `g`-periodic
`B` (`g ≥ 1`, `j ≥ 1`), if the residue set of `jB` is large enough — `j·|res B| ≤ |res(jB)| + (j−1)`,
i.e. `|res(jB)| ≥ j·|res B| − (j−1)` — then the density-Kneser inequality
`j·d(B) − (j−1)/g ≤ d(jB)` holds. Both densities are computed EXACTLY by `lowerDensity_periodic`
(`jB` is periodic by `sumset_periodic`), so the analytic clause collapses to the finite ℤ/gℤ statement.
This is the reduction that will turn finite Kneser's residue bound directly into clause (a) of
`KneserDensityResidue` once the periodic superset `B₁` is constructed. -/
lemma lowerDensity_sumset_ge_of_card {B : Set ℕ} {g j : ℕ} (hg : 1 ≤ g) (hj : 1 ≤ j)
    (hper : ∀ x ∈ B, x + g ∈ B)
    (hcard : j * ((Finset.range g).filter (fun r => ∃ n ∈ B, n % g = r)).card
        ≤ ((Finset.range g).filter (fun r => ∃ n ∈ sumset B j, n % g = r)).card + (j - 1)) :
    (j : ℝ) * lowerDensity B - ((j : ℝ) - 1) / (g : ℝ) ≤ lowerDensity (sumset B j) := by
  have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hperj : ∀ x ∈ sumset B j, x + g ∈ sumset B j := sumset_periodic hj hper
  rw [lowerDensity_periodic hg hper, lowerDensity_periodic hg hperj]
  set R := ((Finset.range g).filter (fun r => ∃ n ∈ B, n % g = r)).card with hR
  set Rj := ((Finset.range g).filter (fun r => ∃ n ∈ sumset B j, n % g = r)).card with hRj
  -- cast the finite inequality  j·R ≤ Rj + (j−1)  to  j·R − (j−1) ≤ Rj  over ℝ
  have hcard' : (j : ℝ) * R - ((j : ℝ) - 1) ≤ (Rj : ℝ) := by
    have h0 : (j : ℝ) * R ≤ (Rj : ℝ) + ((j - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    have hjc : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub hj]; push_cast; ring
    rw [hjc] at h0; linarith
  calc (j : ℝ) * ((R : ℝ) / g) - ((j : ℝ) - 1) / g
      = ((j : ℝ) * R - ((j : ℝ) - 1)) / g := by rw [← mul_div_assoc, div_sub_div_same]
    _ ≤ (Rj : ℝ) / g := by rw [div_le_div_iff_of_pos_right hg0]; exact hcard'

/-- **The `g ≤ (j−1)·h` bookkeeping of density-Kneser** (HHP07 Theorem 10, step 2 — elementary,
kernel-pure). This is the arithmetic that turns the *density* output of Kneser's theorem into the modulus
bound `g ≤ jh`. Phrased abstractly over the real densities `D = d(B₁)` and `Dj = d(jB₁)`:

given the density-Kneser inequality `j·D − (j−1)/g ≤ Dj` together with `D ≥ β`, `Dj ≤ 1`
(any density is `≤ 1`, `lowerDensity_le_one`), `g ≥ 1`, and `1 + 1/h ≤ j·β`
(which holds for `j = ⌈(1/β)(1+1/h)⌉`), one concludes `g ≤ (j−1)·h`.

This is exactly the paper's chain `1 ≥ d(jB₁) ≥ jβ − (j−1)/g  ⟹  g ≤ (j−1)/(jβ−1) ≤ (j−1)h ≤ jh`.
Note `j ≥ 2` is *forced* here (it is not assumed): `1/h ≤ (j−1)/g` with `1/h > 0` makes `j−1 > 0`. -/
lemma kneser_g_le_of_density {β D Dj : ℝ} {g j h : ℕ}
    (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hjβ : 1 + 1 / (h : ℝ) ≤ (j : ℝ) * β)
    (hDβ : β ≤ D) (hDj1 : Dj ≤ 1)
    (hdens : (j : ℝ) * D - ((j : ℝ) - 1) / (g : ℝ) ≤ Dj) :
    g ≤ (j - 1) * h := by
  have hg' : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hh' : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  -- d(jB₁) ≤ 1 and the Kneser inequality give  j·D − (j−1)/g ≤ 1.
  have h1 : (j : ℝ) * D - ((j : ℝ) - 1) / (g : ℝ) ≤ 1 := le_trans hdens hDj1
  -- monotonicity  D ≥ β  gives  j·β ≤ j·D.
  have hjD : (j : ℝ) * β ≤ (j : ℝ) * D := mul_le_mul_of_nonneg_left hDβ hj0
  -- hence  1/h ≤ (j−1)/g.
  have hkey : 1 / (h : ℝ) ≤ ((j : ℝ) - 1) / (g : ℝ) := by linarith
  -- cross-multiply (h, g > 0):  g ≤ (j−1)·h  in ℝ.
  have hcross : (1 : ℝ) * (g : ℝ) ≤ ((j : ℝ) - 1) * (h : ℝ) := (div_le_div_iff₀ hh' hg').mp hkey
  -- the same forces j ≥ 2 (so the ℕ subtraction `j − 1` is faithful): if `j − 1 ≤ 0` then with
  -- `h > 0` the RHS `(j−1)·h ≤ 0 < 1 ≤ g`, contradicting `hcross`.
  have hjm1 : (0 : ℝ) < (j : ℝ) - 1 := by nlinarith [hcross, hg1, hh']
  have hj1 : 1 ≤ j := by
    have h1r : (1 : ℝ) < (j : ℝ) := by linarith
    have : 1 < j := by exact_mod_cast h1r
    omega
  -- transfer  (g:ℝ) ≤ ((j−1)*h : ℕ)  to ℕ.
  have hcast : ((j : ℝ) - 1) * (h : ℝ) = (((j - 1) * h : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hj1]; ring
  have hfin : (g : ℝ) ≤ (((j - 1) * h : ℕ) : ℝ) := by rw [← hcast]; linarith [hcross]
  exact_mod_cast hfin

/-! ### The cited deep step: the two Kneser theorems, as a named hypothesis `Prop`.

The deep content is isolated in the single literature hypothesis `KneserDensityResidue` below. It states
the **genuine density-Kneser inequality** `d(jB₁) ≥ j·d(B₁) − (j−1)/g` (raw Kneser output) rather than
the pre-digested numeric bound `g ≤ jh`; the latter is *derived* (`kneser_g_le_of_density`) in the
theorem `thm10_kneser_descent`, from `KneserDensityResidue` + elementary density arithmetic. So the
cited surface contains only the two Kneser theorems, not their arithmetic consequences. -/

/-- **The cited deep step: Kneser's density theorem on ℤ + the finite-form residue extraction**, as a
named hypothesis `Prop` (it bundles the two Kneser theorems, both absent from mathlib). Theorem 10 takes
it as an explicit hypothesis; nothing here assumes it as an axiom.

For every `A` with `d(hA) ≥ β` (`0 < β ≤ 1`, `h ≥ 1`) and every `j` with the Kneser precondition
`j·β > 1` (so `j·d(hA) > 1`), there are a modulus `g ≥ 1`, an offset `a₀`, and a superset `B₁ ⊇ hA`
with:
* the **density-Kneser inequality** `d(jB₁) ≥ j·d(B₁) − (j−1)/g` — the *quantitative* conclusion of
  **Kneser's theorem on addition of sequences of integers** (lower-density form, [Kneser 1953];
  Halberstam–Roth *Sequences* Ch. 1; HHP07 refs [9,10,4,12]). [The companion clause `g + B₁ ⊆ B₁`
  (`B₁` is `g`-periodic) and `jB₁ ∖ jB` finite are part of the same theorem but unused downstream, so
  omitted to keep the cited surface minimal.]
* the **single-residue conclusion** `∀ a ∈ A, a₀ ≤ a ∧ g ∣ a − a₀` (`|Ā| = 1` in `ℤ/gℤ`) and the
  **AP-cofiniteness** `jhA ∼ jB₁` — that `jhA` (`= jB`, by `sumset_sumset`) is cofinite *within its
  arithmetic progression* `{jh·a₀ + g·m : m ∈ ℕ}`, i.e. the complement of `jhA` inside that AP is finite
  — from **Kneser's theorem on addition of sets in an abelian group** (finite form, [Kneser 1953/1955];
  Nathanson, *Inverse Problems* Ch. 4; HHP07 refs [9,10,8,11]), via the period of `gĀ` and the minimality
  of `g`. The further descent `jhA ∼ jB₁ ⟹ jhA₁ ∼ ℕ` (`A₁ = (A − a₀)/g`) is NOT asserted here — it is
  proven (`cofinite_of_finite_ap_diff`, the affine-bijection finiteness transfer).

The numeric bound `g ≤ jh` is **NOT asserted here** — `thm10_kneser_descent` derives it from the density
inequality above. The affine structure `A = a₀ + g·A₁` is likewise derived (`affine_image_of_mod`).

**Discharge path**: (i) finite Kneser, via a sumset-stabilizer/`addStab` API (`Kneser.lean`); (ii)
density Kneser on `ℤ` (builds on (i) + lower density; the prime-modulus case of the density clause is
`lowerDensity_sumset_ge_prime_min`). The elementary bookkeeping (iii) — `g ≤ jh`, residue→affine,
AP→ℕ descent, the `Δ`-descent — is proven. -/
def KneserDensityResidue : Prop :=
  ∀ (A : Set ℕ) (h : ℕ), 1 ≤ h → ∀ (β : ℝ), 0 < β → β ≤ 1 →
    β ≤ lowerDensity (sumset A h) → ∀ (j : ℕ), 1 < (j : ℝ) * β →
    ∃ (g a₀ : ℕ) (B₁ : Set ℕ),
      1 ≤ g ∧ sumset A h ⊆ B₁ ∧
      (j : ℝ) * lowerDensity B₁ - ((j : ℝ) - 1) / (g : ℝ) ≤ lowerDensity (sumset B₁ j) ∧
      (∀ a ∈ A, a₀ ≤ a ∧ (a - a₀) % g = 0) ∧
      (Set.range (fun m : ℕ => (j * h) * a₀ + g * m) \ sumset A (j * h)).Finite

/-! ### Affine descent of `Δ` and the elementary descent bookkeeping (all proven kernel-pure).

These lemmas discharge every elementary step of Theorem 10's proof (the `g ≤ jh` arithmetic lives above
in `kneser_g_le_of_density`). The reduction `thm10_kneser_descent` — assembling them with the deep
hypothesis `KneserDensityResidue` — is stated *after* them (`affine_image_of_mod` and `cofinite_of_finite_ap_diff`
are forward references Lean cannot resolve, so order matters). -/

/-- **Affine descent for the ordinary sumset**: if `A = a₀ + g·A₁`, then `k·A = k·a₀ + g·(k·A₁)`
(`sumset A k = (fun m => k*a₀ + g*m) '' sumset A₁ k`). The ordinary-sumset analogue of
`restrictedSumset_affine_image` — simpler, since `sumset` allows repetition so no injectivity/cardinality
bookkeeping is needed. Together with `sumset_sumset` this is the algebra by which the cofinite conclusion
`jhA ∼ jB₁` descends to `jhA₁ ∼ ℕ` in the use of `KneserDensityResidue`'s cofinite clause. -/
lemma sumset_affine_image {A₁ : Set ℕ} {g a₀ k : ℕ}
    (A : Set ℕ) (hAeq : A = (fun x => a₀ + g * x) '' A₁) :
    sumset A k = (fun m => k * a₀ + g * m) '' (sumset A₁ k) := by
  classical
  ext n
  subst hAeq
  constructor
  · rintro ⟨F, hF, hFsum⟩
    choose G hG hGeq using hF
    refine ⟨∑ i, G i, ⟨G, hG, rfl⟩, ?_⟩
    have key : ∑ i : Fin k, F i = k * a₀ + g * ∑ i, G i := by
      rw [Finset.sum_congr rfl (fun i _ => (hGeq i).symm), Finset.sum_add_distrib, Finset.sum_const,
        ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    show k * a₀ + g * (∑ i, G i) = n
    rw [← key, hFsum]
  · rintro ⟨m, ⟨G, hG, hGsum⟩, hmn⟩
    refine ⟨fun i => a₀ + g * G i, fun i => ⟨G i, hG i, rfl⟩, ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hGsum]
    exact hmn

/-- **The cofinite descent through the affine bijection** (proven kernel-pure). If `A = a₀ + g·A₁`
(`g ≥ 1`) and `k·A` is **cofinite within its arithmetic progression** `{k·a₀ + g·m : m ∈ ℕ}` (i.e. the
complement of `k·A` *inside that AP* is finite), then `k·A₁` is cofinite in `ℕ`. This is the paper's
descent `jhA ∼ jB₁ ⟹ jhA₁ ∼ ℕ`: the strictly-monotone affine map `m ↦ k·a₀ + g·m` is an injection
`ℕ ↪ AP` carrying `k·A₁` onto `k·A`, so finiteness of the AP-complement transfers to `ℕ`-cofiniteness of
`k·A₁`. Uses `sumset_affine_image` (the algebra) + `Set.image_diff`/`Set.Finite.of_finite_image`. -/
lemma cofinite_of_finite_ap_diff {A₁ : Set ℕ} {g a₀ k : ℕ} (hg : 1 ≤ g)
    (A : Set ℕ) (hAeq : A = (fun x => a₀ + g * x) '' A₁)
    (hfin : (Set.range (fun m : ℕ => k * a₀ + g * m) \ sumset A k).Finite) :
    Cofinite (sumset A₁ k) := by
  have hinj : Function.Injective (fun m : ℕ => k * a₀ + g * m) := by
    intro a b hab
    simp only [add_right_inj] at hab
    exact Nat.eq_of_mul_eq_mul_left (by omega) hab
  rw [sumset_affine_image A hAeq] at hfin
  have himg : Set.range (fun m : ℕ => k * a₀ + g * m) \
        (fun m : ℕ => k * a₀ + g * m) '' (sumset A₁ k)
      = (fun m : ℕ => k * a₀ + g * m) '' {n | n ∉ sumset A₁ k} := by
    rw [← Set.image_univ, ← Set.image_sdiff hinj]
    congr 1
    ext n; simp
  rw [himg] at hfin
  exact Set.Finite.of_finite_image hfin hinj.injOn

/-- If `A = a₀ + g·A₁` (the affine image, `g ≥ 1`), then the restricted `k`-fold sumset of `A` is the
affine image of that of `A₁`: `k×A = k·a₀ + g·(k×A₁)`. -/
lemma restrictedSumset_affine_image {A₁ : Set ℕ} {g a₀ k : ℕ} (hg : 1 ≤ g)
    (A : Set ℕ) (hAeq : A = (fun x => a₀ + g * x) '' A₁) :
    restrictedSumset A k = (fun m => k * a₀ + g * m) '' (restrictedSumset A₁ k) := by
  classical
  have hinj : Function.Injective (fun x : ℕ => a₀ + g * x) := by
    intro a b hab
    simp only [add_right_inj] at hab
    exact Nat.eq_of_mul_eq_mul_left hg hab
  have hsumid : ∀ (S' : Finset ℕ), S'.card = k →
      ∑ s ∈ S', (a₀ + g * s) = k * a₀ + g * (∑ s ∈ S', s) := by
    intro S' hc
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hc, smul_eq_mul]
  ext n
  constructor
  · rintro ⟨T, hTsub, hTcard, hTsum⟩
    subst hAeq
    obtain ⟨S', hS'sub, hS'img⟩ := (Finset.subset_set_image_iff).1 hTsub
    have hcard : S'.card = k := by
      have h2 : (S'.image (fun x => a₀ + g * x)).card = S'.card :=
        Finset.card_image_of_injective _ hinj
      rw [hS'img] at h2; omega
    refine ⟨∑ s ∈ S', s, ⟨S', hS'sub, hcard, rfl⟩, ?_⟩
    have hsum : ∑ t ∈ T, t = ∑ s ∈ S', (a₀ + g * s) := by
      rw [← hS'img, Finset.sum_image (fun x _ y _ h => hinj h)]
    show k * a₀ + g * (∑ s ∈ S', s) = n
    rw [← hsumid S' hcard, ← hsum, hTsum]
  · rintro ⟨m, ⟨T, hTsub, hTcard, hTsum⟩, hmn⟩
    subst hAeq
    refine ⟨T.image (fun x => a₀ + g * x), ?_, ?_, ?_⟩
    · intro y hy
      simp only [Finset.coe_image, Set.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hTsub hx, rfl⟩
    · rw [Finset.card_image_of_injective _ hinj, hTcard]
    · rw [Finset.sum_image (fun x _ y _ h => hinj h), hsumid T hTcard, hTsum, ← hmn]

/-- An eventual gap bound transfers across the strictly-increasing affine map `m ↦ c + g·m`
(`g ≥ 1`), with the gap scaling by `g`. -/
lemma EvGapLe_affine_image {X : Set ℕ} {g c d : ℕ} (hg : 1 ≤ g) (h : EvGapLe X d) :
    EvGapLe ((fun m => c + g * m) '' X) (g * d) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨c + g * N, ?_⟩
  intro w hw hwN
  obtain ⟨x, hx, hxw⟩ := hw
  have hxw' : c + g * x = w := hxw
  subst hxw'
  have hNx : N ≤ x := by
    have h1 : g * N ≤ g * x := by omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  obtain ⟨y, hy, hxy, hyd⟩ := hN x hx hNx
  refine ⟨c + g * y, ⟨y, hy, rfl⟩, ?_, ?_⟩
  · have : g * x < g * y := mul_lt_mul_of_pos_left hxy (by omega)
    omega
  · have h2 : g * y ≤ g * (x + d) := Nat.mul_le_mul (le_refl g) hyd
    rw [Nat.mul_add] at h2
    omega

/-- **Affine descent of finiteness**: if `A = a₀ + g·A₁` (`g ≥ 1`) and `Δ(k×A₁)` is finite, then so is
`Δ(k×A)` — restricting the base affinely cannot unbound the gaps. (Step (4) of Theorem 10's proof.) -/
lemma Delta_descent_lt_top {A₁ : Set ℕ} {g a₀ k : ℕ} (hg : 1 ≤ g)
    (A : Set ℕ) (hAeq : A = (fun x => a₀ + g * x) '' A₁)
    (hfin : Delta (restrictedSumset A₁ k) < ⊤) :
    Delta (restrictedSumset A k) < ⊤ := by
  rw [Delta_lt_top_iff] at hfin ⊢
  obtain ⟨d, hd⟩ := hfin
  refine ⟨g * d, ?_⟩
  rw [restrictedSumset_affine_image hg A hAeq]
  exact EvGapLe_affine_image hg hd

/-- **Residue-extraction bridge** (step (3)→(4)): if every `a ∈ A` lies in the residue class `a₀`
mod `g` (`a₀ ≤ a` and `g ∣ a − a₀`), then `A` is exactly the affine image `a₀ + g·A₁` with
`A₁ = (A − a₀)/g` — the input shape that `Delta_descent_lt_top` consumes. Turns finite Kneser's
`|Ā| = 1` conclusion into the affine descent. Elementary (modular arithmetic), kernel-pure. -/
lemma affine_image_of_mod {A : Set ℕ} {g a₀ : ℕ}
    (hcong : ∀ a ∈ A, a₀ ≤ a ∧ (a - a₀) % g = 0) :
    A = (fun x => a₀ + g * x) '' ((fun a => (a - a₀) / g) '' A) := by
  ext a
  constructor
  · intro ha
    obtain ⟨hle, hmod⟩ := hcong a ha
    refine ⟨(a - a₀) / g, ⟨a, ha, rfl⟩, ?_⟩
    show a₀ + g * ((a - a₀) / g) = a
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod), Nat.add_sub_cancel' hle]
  · rintro ⟨x, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨hle, hmod⟩ := hcong b hb
    show a₀ + g * ((b - a₀) / g) ∈ A
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod), Nat.add_sub_cancel' hle]
    exact hb

/-- **The Kneser-dependent reduction of HHP07 Theorem 10**, a *proven theorem* from the hypothesis
`KneserDensityResidue`:
`A` with `d(hA) ≥ β` lies in a single residue class `a₀` mod some `g ∈ [1, jh]` (`j = ⌈(1/β)(1+1/h)⌉`),
and the descended dilated base `(jh)·A₁` is cofinite. Derived from the deep hypothesis `KneserDensityResidue`
by establishing the Kneser precondition `j·β > 1` (from the ceiling), deriving the modulus bound
`g ≤ (j−1)h ≤ jh` from the density inequality (`kneser_g_le_of_density`), and descending the
AP-cofiniteness `jhA ∼ jB₁` to `jhA₁ ∼ ℕ` (`cofinite_of_finite_ap_diff`). The residue conclusion is
passed through; `g ≤ jh` and the AP→ℕ descent are the parts moved from trusted to proven. -/
theorem thm10_kneser_descent (hK : KneserDensityResidue)
    (A : Set ℕ) (h : ℕ) (hh : 1 ≤ h) (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hd : β ≤ lowerDensity (sumset A h)) :
    ∃ (g a₀ : ℕ),
      1 ≤ g ∧ g ≤ ⌈(1 / β) * (1 + 1 / (h : ℝ))⌉₊ * h ∧
      (∀ a ∈ A, a₀ ≤ a ∧ (a - a₀) % g = 0) ∧
      Cofinite (sumset ((fun a => (a - a₀) / g) '' A) (⌈(1 / β) * (1 + 1 / (h : ℝ))⌉₊ * h)) := by
  set j := ⌈(1 / β) * (1 + 1 / (h : ℝ))⌉₊ with hjdef
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have hh' : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  -- j ≥ (1/β)(1+1/h), so j·β ≥ 1 + 1/h > 1 (the Kneser precondition, and the bound `kneser_g_le` needs).
  have hceil : (1 / β) * (1 + 1 / (h : ℝ)) ≤ (j : ℝ) := Nat.le_ceil _
  have hjβ' : 1 + 1 / (h : ℝ) ≤ (j : ℝ) * β := by
    have hmul := mul_le_mul_of_nonneg_right hceil (le_of_lt hβ)
    have e : (1 / β) * (1 + 1 / (h : ℝ)) * β = 1 + 1 / (h : ℝ) := by
      rw [mul_comm (1 / β) (1 + 1 / (h : ℝ)), mul_assoc, one_div_mul_cancel hβ0, mul_one]
    rwa [e] at hmul
  have hjβ1 : 1 < (j : ℝ) * β := lt_of_lt_of_le (by linarith [one_div_pos.mpr hh']) hjβ'
  obtain ⟨g, a₀, B₁, hg, hsub, hdineq, hcong, hapfin⟩ :=
    hK A h hh β hβ hβ1 hd j hjβ1
  -- d(B₁) ≥ d(hA) ≥ β (monotonicity); d(jB₁) ≤ 1; the density inequality ⟹ g ≤ (j−1)h ≤ jh.
  have hdB₁ : β ≤ lowerDensity B₁ := le_trans hd (lowerDensity_mono hsub)
  have hgjh : g ≤ (j - 1) * h :=
    kneser_g_le_of_density hg hh hjβ' hdB₁ (lowerDensity_le_one _) hdineq
  -- descend the AP-cofiniteness of jhA to ℕ-cofiniteness of jhA₁ via the affine bijection.
  have hAeq : A = (fun x => a₀ + g * x) '' ((fun a => (a - a₀) / g) '' A) := affine_image_of_mod hcong
  have hcof : Cofinite (sumset ((fun a => (a - a₀) / g) '' A) (j * h)) :=
    cofinite_of_finite_ap_diff hg A hAeq hapfin
  exact ⟨g, a₀, hg, le_trans hgjh (mul_le_mul_left (Nat.sub_le j 1) h), hcong, hcof⟩

/-! ### Theorem 10. -/

/-- The core fact behind Theorem 10: the bound `K = k(jh)` works for *every* density-`≥β` base — i.e.
`k1Bounds β h (k(jh))`. Theorem 10 is `sInf_le` of this; the nonemptiness of `{K | k1Bounds β h K}`
(hence `k₁` well-defined) is its witness. -/
theorem k1Bounds_kFun_mul (hK : KneserDensityResidue) (hC : Conjecture2)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {h : ℕ} (hh : 1 ≤ h) :
    k1Bounds β h (kFun (⌈(1 / β) * (1 + 1 / (h : ℝ))⌉₊ * h)) := by
  set j := ⌈(1 / β) * (1 + 1 / (h : ℝ))⌉₊ with hjdef
  -- j ≥ 1 (ceiling of a positive real)
  have hjpos : 0 < j := by
    rw [hjdef, Nat.ceil_pos]
    have hhr : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have : (0 : ℝ) < 1 + 1 / (h : ℝ) := by positivity
    positivity
  have hjh : 1 ≤ j * h := by
    have := Nat.mul_le_mul hjpos hh
    simpa using this
  intro A hdA
  -- the Kneser-dependent descent: A lies in one residue class mod g, descended base cofinite
  obtain ⟨g, a₀, hg, _hgle, hcong, hcof⟩ := thm10_kneser_descent hK A h hh β hβ hβ1 hdA
  -- the affine structure A = a₀ + g·A₁ (derived from the residue condition)
  set A₁ := (fun a => (a - a₀) / g) '' A with hA₁def
  have hAeq : A = (fun x => a₀ + g * x) '' A₁ := affine_image_of_mod hcong
  -- Conjecture 2 at order j*h gives the uniform bound kFun (j*h)
  obtain ⟨K, hKb⟩ := hC (j * h) hjh
  have hne : {K : ℕ | kBounds (j * h) K}.Nonempty := ⟨K, hKb⟩
  have hmem : kBounds (j * h) (kFun (j * h)) := Nat.sInf_mem hne
  obtain ⟨k, hkle, hkfin⟩ := hmem A₁ hcof
  exact ⟨k, hkle, Delta_descent_lt_top hg A hAeq hkfin⟩

/-- **HHP07 Theorem 10** (conditional on the OPEN Conjecture 2). For every `0 < β ≤ 1` and `h ≥ 1`,
`k₁(β, h) ≤ k(⌈(1/β)(1 + 1/h)⌉ · h)`.

Conditional exactly as in the paper (`Conjecture2` is a hypothesis, not an axiom), plus the cited
Kneser input as the named hypothesis `KneserDensityResidue`; the affine descent and the `k`/`k₁` `sInf`
framing are proven kernel-pure. -/
theorem erdos_880_thm10 (hK : KneserDensityResidue) (hC : Conjecture2)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {h : ℕ} (hh : 1 ≤ h) :
    k1Fun β h ≤ kFun (⌈(1 / β) * (1 + 1 / (h : ℝ))⌉₊ * h) :=
  Nat.sInf_le (k1Bounds_kFun_mul hK hC hβ hβ1 hh)

/-! ### The lower half of the sandwich: `k(h) ≤ k₁(β, h)` (UNCONDITIONAL, kernel-pure).

Theorem 10 gives the *upper* bound `k₁(β,h) ≤ k(jh)`. The *lower* bound `k(h) ≤ k₁(β,h)` (for `β ≤ 1`,
once `k₁` is well-defined) is unconditional and needs no Kneser: a cofinite `hA` has density `1 ≥ β`, so
the density-`≥β` family of bases is *larger* than the cofinite family, making `k₁` the harder maximum.
Together: `k(h) ≤ k₁(β, h) ≤ k(⌈(1/β)(1+1/h)⌉ · h)`. -/

/-- `k₁Bounds β h K ⟹ kBounds h K` (for `β ≤ 1`): every cofinite-`hA` base has `d(hA) = 1 ≥ β`, so a
bound that works for all density-`≥β` bases works a fortiori for the cofinite ones. -/
lemma kBounds_of_k1Bounds {β : ℝ} (hβ1 : β ≤ 1) {h K : ℕ} (hk1 : k1Bounds β h K) :
    kBounds h K := by
  intro A hcof
  refine hk1 A ?_
  rw [lowerDensity_eq_one_of_cofinite hcof]
  exact hβ1

/-- **`k(h) ≤ k₁(β, h)`** for `β ≤ 1`, whenever `k₁(β,h)` is well-defined (`{K | k1Bounds β h K}`
nonempty — e.g. under Conjecture 2 via Theorem 10). Unconditional, kernel-pure. -/
lemma kFun_le_k1Fun {β : ℝ} (hβ1 : β ≤ 1) (h : ℕ) (hne : {K | k1Bounds β h K}.Nonempty) :
    kFun h ≤ k1Fun β h :=
  Nat.sInf_le (kBounds_of_k1Bounds hβ1 (Nat.sInf_mem hne))

/-- **The full sandwich** (HHP07 Theorem 10 + its unconditional lower companion): assuming Conjecture 2,
for `0 < β ≤ 1` and `h ≥ 1`,
`k(h) ≤ k₁(β, h) ≤ k(⌈(1/β)(1 + 1/h)⌉ · h)`.
The right inequality is Theorem 10 (uses `KneserDensityResidue` via `thm10_kneser_descent`); the left is unconditional
(`kFun_le_k1Fun`, no Kneser), valid because `k₁` is well-defined here (witnessed by `k1Bounds_kFun_mul`). -/
theorem erdos_880_thm10_sandwich (hK : KneserDensityResidue) (hC : Conjecture2)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) {h : ℕ} (hh : 1 ≤ h) :
    kFun h ≤ k1Fun β h ∧
      k1Fun β h ≤ kFun (⌈(1 / β) * (1 + 1 / (h : ℝ))⌉₊ * h) :=
  ⟨kFun_le_k1Fun hβ1 h ⟨_, k1Bounds_kFun_mul hK hC hβ hβ1 hh⟩, erdos_880_thm10 hK hC hβ hβ1 hh⟩

end LeanGallery.Combinatorics.Erdos880
