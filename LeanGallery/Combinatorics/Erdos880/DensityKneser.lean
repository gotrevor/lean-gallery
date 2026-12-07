/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import LeanGallery.Combinatorics.Erdos880.Thm10
import LeanGallery.Combinatorics.Erdos880.Kneser

/-!
# The residue bridge: density-Kneser clause (a) ⟷ a finite ℤ/gℤ sumset inequality

This file links the **density side** (`Thm10.lean`'s `lowerDensity_periodic`, `lowerDensity_sumset_ge_of_card`)
to the **finite side** (`Kneser.lean`'s `iterAdd`, `iterated_cauchy_davenport`) for discharging clause (a)
of `KneserDensityResidue` (`Thm10.lean`).

The key structural facts:
* `resZ g X` — the residue set of `X ⊆ ℕ` inside `ℤ/gℤ`.
* `resZ_sumset` : `resZ g (jB) = iterAdd (resZ g B) j` (the residue set of the `j`-fold sumset is the
  `j`-fold ℤ/gℤ sumset of residues), by induction via `sumset_succ` + `resZ_minkowski`.
* `resZ_card_eq` : `|resZ g X| = |res X|`, the bridge to the ℕ-residue filter used by
  `lowerDensity_periodic`.

Assembling these with iterated Cauchy–Davenport gives `lowerDensity_sumset_ge_prime`: **for a prime
modulus** and a non-saturating iterate, clause (a) `j·d(B) − (j−1)/p ≤ d(jB)` holds *unconditionally and
kernel-pure*. (Composite moduli need full Kneser, via the `addStab` stabilizer machinery of `Kneser.lean`.)
-/

namespace LeanGallery.Combinatorics.Erdos880

open Finset Pointwise
open scoped BigOperators

/-- The residue set of `X ⊆ ℕ` inside `ℤ/gℤ`. -/
noncomputable def resZ (g : ℕ) [NeZero g] (X : Set ℕ) : Finset (ZMod g) := by
  classical
  exact Finset.univ.filter (fun z => ∃ n ∈ X, (n : ZMod g) = z)

lemma mem_resZ {g : ℕ} [NeZero g] {X : Set ℕ} {z : ZMod g} :
    z ∈ resZ g X ↔ ∃ n ∈ X, (n : ZMod g) = z := by
  classical
  simp [resZ]

lemma resZ_singleton_zero (g : ℕ) [NeZero g] : resZ g {(0 : ℕ)} = {0} := by
  ext z
  rw [mem_resZ]
  simp only [Set.mem_singleton_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨n, rfl, rfl⟩; simp
  · rintro rfl; exact ⟨0, rfl, by simp⟩

/-- `resZ` carries the Minkowski sum of sets to the pointwise sumset of residue finsets. -/
lemma resZ_minkowski {g : ℕ} [NeZero g] (X Y : Set ℕ) :
    resZ g {n | ∃ a ∈ X, ∃ b ∈ Y, a + b = n} = resZ g X + resZ g Y := by
  ext z
  rw [mem_resZ, Finset.mem_add]
  constructor
  · rintro ⟨n, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨(a : ZMod g), mem_resZ.mpr ⟨a, ha, rfl⟩, (b : ZMod g), mem_resZ.mpr ⟨b, hb, rfl⟩, by
      push_cast; ring⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_resZ.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_resZ.mp hy
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by push_cast; ring⟩

/-- **The residue set of the `j`-fold sumset is the `j`-fold ℤ/gℤ sumset of residues.**
`resZ (jB) = iterAdd (resZ B) j`. By induction on `j` via `sumset_succ` + `resZ_minkowski`. -/
lemma resZ_sumset {g : ℕ} [NeZero g] (B : Set ℕ) (j : ℕ) :
    resZ g (sumset B j) = Erdos880Kneser.iterAdd (resZ g B) j := by
  induction j with
  | zero => rw [sumset_zero, Erdos880Kneser.iterAdd_zero, resZ_singleton_zero]
  | succ k ih =>
    rw [sumset_succ, resZ_minkowski, ih, Erdos880Kneser.iterAdd_succ]

open Classical in
/-- **Card bridge**: the ℤ/gℤ residue finset has the same size as the ℕ-residue filter used by
`lowerDensity_periodic`. Mapped through `ZMod.val` into ℕ (canonical `DecidableEq`) to avoid a
`DecidablePred`/`DecidableEq` instance clash on the ℤ/gℤ side. -/
lemma resZ_card_eq {g : ℕ} [NeZero g] (X : Set ℕ) :
    (resZ g X).card = ((Finset.range g).filter (fun r => ∃ n ∈ X, n % g = r)).card := by
  classical
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  set R := (Finset.range g).filter (fun r => ∃ n ∈ X, n % g = r) with hRdef
  have himg : R = (resZ g X).image ZMod.val := by
    ext r
    constructor
    · intro hr
      rw [hRdef, Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨_, n, hn, hnr⟩ := hr
      refine Finset.mem_image.mpr ⟨(n : ZMod g), mem_resZ.mpr ⟨n, hn, rfl⟩, ?_⟩
      rw [ZMod.val_natCast, hnr]
    · intro hr
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨n, hn, rfl⟩ := mem_resZ.mp hz
      rw [hRdef, Finset.mem_filter, Finset.mem_range, ZMod.val_natCast]
      exact ⟨Nat.mod_lt _ hg, n, hn, rfl⟩
  rw [himg, Finset.card_image_of_injOn ((ZMod.val_injective g).injOn)]

/-- **Exact density of a sumset of a periodic set**: `d(jB) = |iterAdd (resZ g B) j| / g` for a
`g`-periodic `B` (`g ≥ 1`, `j ≥ 1`). Combines `lowerDensity_periodic` (on `jB`, periodic by
`sumset_periodic`) with the residue bridges. The density of `jB` is *exactly* `1/g` times the size of the
`j`-fold ℤ/gℤ sumset of `B`'s residues — the foundation under the `≥` clause-(a) bound. -/
lemma lowerDensity_sumset_eq {B : Set ℕ} {g j : ℕ} [NeZero g] (hj : 1 ≤ j)
    (hper : ∀ x ∈ B, x + g ∈ B) :
    lowerDensity (sumset B j) = ((Erdos880Kneser.iterAdd (resZ g B) j).card : ℝ) / (g : ℝ) := by
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  rw [lowerDensity_periodic hg (sumset_periodic hj hper), ← resZ_card_eq (sumset B j), resZ_sumset]

open Classical in
/-- **Density-Kneser clause (a) for prime modulus, non-saturating case — kernel-pure.** For a `p`-periodic
nonempty `B` (`p` prime, `j ≥ 1`) whose residue count does not saturate (`j·|res B| − (j−1) ≤ p`), the
density-Kneser inequality `j·d(B) − (j−1)/p ≤ d(jB)` holds *unconditionally*. Assembles: the residue
bridge `res(jB) = iterAdd(res B)` + iterated Cauchy–Davenport `|jS| ≥ min(p, j|S|−(j−1))` + the
finite→density reduction `lowerDensity_sumset_ge_of_card`. This DISCHARGES clause (a) of
`KneserDensityResidue` whenever the Kneser period is prime and the iterate is below saturation. -/
lemma lowerDensity_sumset_ge_prime {B : Set ℕ} {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hper : ∀ x ∈ B, x + p ∈ B) (hBne : B.Nonempty)
    (hsat : j * ((Finset.range p).filter (fun r => ∃ n ∈ B, n % p = r)).card - (j - 1) ≤ p) :
    (j : ℝ) * lowerDensity B - ((j : ℝ) - 1) / (p : ℝ) ≤ lowerDensity (sumset B j) := by
  classical
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hp1 : 1 ≤ p := hp.pos
  set RB := ((Finset.range p).filter (fun r => ∃ n ∈ B, n % p = r)).card with hRB
  have hcardB : (resZ p B).card = RB := resZ_card_eq B
  have hSne : (resZ p B).Nonempty := by
    obtain ⟨b, hb⟩ := hBne
    exact ⟨(b : ZMod p), mem_resZ.mpr ⟨b, hb, rfl⟩⟩
  have hcardjB : ((Finset.range p).filter (fun r => ∃ n ∈ sumset B j, n % p = r)).card
      = (Erdos880Kneser.iterAdd (resZ p B) j).card := by
    rw [← resZ_card_eq (sumset B j), resZ_sumset]
  have hCD : min p (j * (resZ p B).card - (j - 1)) ≤ (Erdos880Kneser.iterAdd (resZ p B) j).card :=
    Erdos880Kneser.iterated_cauchy_davenport hp hSne j hj
  rw [hcardB, min_eq_right hsat, ← hcardjB] at hCD
  -- hCD : j * RB - (j-1) ≤ |res(jB)|.   Need : j * RB ≤ |res(jB)| + (j-1).
  have hRBpos : 0 < RB := hcardB ▸ Finset.Nonempty.card_pos hSne
  have hjle : j ≤ j * RB := Nat.le_mul_of_pos_right j hRBpos
  have hcard : j * RB
      ≤ ((Finset.range p).filter (fun r => ∃ n ∈ sumset B j, n % p = r)).card + (j - 1) := by omega
  exact lowerDensity_sumset_ge_of_card hp1 hj hper hcard

open Classical in
/-- **Unconditional density-Kneser bound for prime modulus (kernel-pure).** For a `p`-periodic nonempty
`B` (`p` prime, `j ≥ 1`):  `min(1, j·d(B) − (j−1)/p) ≤ d(jB)`. The `min(1, ·)` absorbs the saturating
case (where `jB` fills `ℤ/pℤ`, `d(jB)=1`); when `j·d(B)−(j−1)/p ≤ 1` it reduces to clause (a) of
`KneserDensityResidue` (i.e. `lowerDensity_sumset_ge_prime`). Assembles `lowerDensity_sumset_eq` +
`iterated_cauchy_davenport`; no saturation hypothesis. -/
lemma lowerDensity_sumset_ge_prime_min {B : Set ℕ} {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hper : ∀ x ∈ B, x + p ∈ B) (hBne : B.Nonempty) :
    min 1 ((j : ℝ) * lowerDensity B - ((j : ℝ) - 1) / (p : ℝ)) ≤ lowerDensity (sumset B j) := by
  classical
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set S := (resZ p B).card with hSdef
  have hSne : (resZ p B).Nonempty := by
    obtain ⟨b, hb⟩ := hBne
    exact ⟨(b : ZMod p), mem_resZ.mpr ⟨b, hb, rfl⟩⟩
  have hS1 : 1 ≤ S := Finset.Nonempty.card_pos hSne
  have hdB : lowerDensity B = (S : ℝ) / p := by
    rw [lowerDensity_periodic (by exact_mod_cast hp.pos) hper, ← resZ_card_eq B]
  have hdjB : lowerDensity (sumset B j) = ((Erdos880Kneser.iterAdd (resZ p B) j).card : ℝ) / p :=
    lowerDensity_sumset_eq hj hper
  have hCD : min p (j * S - (j - 1)) ≤ (Erdos880Kneser.iterAdd (resZ p B) j).card :=
    Erdos880Kneser.iterated_cauchy_davenport hp hSne j hj
  set M : ℝ := ((min p (j * S - (j - 1)) : ℕ) : ℝ) / p with hMdef
  have hMle : M ≤ lowerDensity (sumset B j) := by
    rw [hdjB, hMdef]; gcongr
  refine le_trans ?_ hMle
  by_cases hc : p ≤ j * S - (j - 1)
  · have : M = 1 := by rw [hMdef, min_eq_left hc, div_self hp0.ne']
    rw [this]; exact min_le_left _ _
  · rw [Nat.not_le] at hc
    have hjs : j - 1 ≤ j * S := le_trans (Nat.sub_le j 1) (Nat.le_mul_of_pos_right j (by omega))
    have hMY : M = (j : ℝ) * lowerDensity B - ((j : ℝ) - 1) / p := by
      rw [hMdef, min_eq_right (le_of_lt hc), hdB, Nat.cast_sub hjs, Nat.cast_sub hj]
      push_cast
      ring
    rw [hMY]; exact min_le_right _ _

end LeanGallery.Combinatorics.Erdos880
