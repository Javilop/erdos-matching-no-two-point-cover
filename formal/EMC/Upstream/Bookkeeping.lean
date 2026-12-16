/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel-Antoniu Bence-Muk
-/
/-
Original upstream code and its MIT license

MIT License

Copyright (c) 2026 Daniel-Antoniu Bence-Muk

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

module

public import EMC.Upstream.Families

/- Adapted from LeanPool 8b871a76 Uniform/NearStar.lean.
Extracted the combinatorial bookkeeping without the slice estimates. -/
@[expose] public section

open Finset

namespace UniformEMC

variable {n : ℕ}
/-- `D`: the members of `F` that contain neither `u` nor `v`. -/
def dPart (F : Finset (Finset (Fin n))) (u v : Fin n) : Finset (Finset (Fin n)) :=
    F.filter fun S => u ∉ S ∧ v ∉ S

/-- `M_u`: the `(r-1)`-subsets `X` of `[n] \ {u, v}` with `X ∪ {u} ∉ F`. -/
def missing (F : Finset (Finset (Fin n))) (r : ℕ) (u v : Fin n) : Finset (Finset (Fin n)) :=
  (({u, v} : Finset (Fin n))ᶜ.powersetCard (r - 1)).filter fun X => insert u X ∉ F

lemma mem_dPart {F : Finset (Finset (Fin n))} {u v : Fin n} {S : Finset (Fin n)} : S ∈ dPart F u v
    ↔ S ∈ F ∧ u ∉ S ∧ v ∉ S := by
  simp [dPart]

lemma subset_pair_compl {u v : Fin n} {X : Finset (Fin n)} : X ⊆ ({u, v} : Finset (Fin n))ᶜ ↔ u ∉ X
    ∧ v ∉ X := by
  rw [subset_compl_comm, insert_subset_iff, singleton_subset_iff, mem_compl, mem_compl]

lemma mem_missing {F : Finset (Finset (Fin n))} {r : ℕ} {u v : Fin n} {X : Finset (Fin n)} :
    X ∈ missing F r u v ↔ (u ∉ X ∧ v ∉ X) ∧ #X = r - 1 ∧ insert u X ∉ F := by
  rw [missing, mem_filter, mem_powersetCard, subset_pair_compl, and_assoc]

/-- **The bookkeeping**: `|F| + C(n-2, r) + |M_u| + |M_v| ≤ C(n, r) + |D|`.  The sets on the left
  are outside `F`, except for `D`. -/
theorem card_bookkeeping {r : ℕ} (hr : 1 ≤ r) {F : Finset (Finset (Fin n))} (hF : ∀ S ∈ F,
    #S = r) {u v : Fin n} (huv : u ≠ v) :
    #F + (n - 2).choose r + (#(missing F r u v) + #(missing F r v u)) ≤ n.choose r + #(dPart F u v)
      := by
  set P := (({u, v} : Finset (Fin n))ᶜ).powersetCard r with hP
  have cP : #P = (n - 2).choose r
    := by rw [hP, card_powersetCard, card_compl, card_pair huv, Fintype.card_fin]
  have hD : dPart F u v ⊆ P := by
    intro S hS
    rw [mem_dPart] at hS
    exact mem_powersetCard.mpr ⟨subset_pair_compl.mpr hS.2, hF S hS.1⟩
  have inj : ∀ (a b : Fin n), Set.InjOn (insert a) (missing F r a b : Set (Finset (Fin n))) := by
    intro a b X hX Y hY h
    rw [mem_coe, mem_missing] at hX hY
    rw [← erase_insert hX.1.1, ← erase_insert hY.1.1, h]
  have cI : ∀ a b, #((missing F r a b).image (insert a)) = #(missing F r a b) := fun a b =>
    card_image_of_injOn (inj a b)
  have mI : ∀ {a b : Fin n} {S : Finset (Fin n)}, a ≠ b → S ∈ (missing F r a b).image (insert a) →
    #S = r ∧ a ∈ S ∧ b ∉ S ∧ S ∉ F := by
    intro a b S hab hS
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hS
    rw [mem_missing] at hX
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hX
    refine ⟨by rw [card_insert_of_notMem h1, h3]; omega, mem_insert_self a X, ?_, h4⟩
    rw [mem_insert, not_or]
    exact ⟨hab.symm, h2⟩
  have d1 : Disjoint F (P \ dPart F u v) := by
    rw [disjoint_left]
    intro S h1 h2
    rw [mem_sdiff, hP, mem_powersetCard, subset_pair_compl] at h2
    exact h2.2 (mem_dPart.mpr ⟨h1, h2.1.1⟩)
  have d2 : Disjoint (F ∪ (P \ dPart F u v)) ((missing F r u v).image (insert u)) := by
    rw [disjoint_left]
    intro S h1 h2
    obtain ⟨-, a2, a3, a4⟩ := mI huv h2
    rcases mem_union.mp h1 with h1 | h1
    · exact a4 h1
    · rw [mem_sdiff, hP, mem_powersetCard, subset_pair_compl] at h1
      exact h1.1.1.1 a2
  have d3 : Disjoint (F ∪ (P \ dPart F u v) ∪ (missing F r u v).image (insert u)) ((missing F r v
    u).image (insert v)) := by
    rw [disjoint_left]
    intro S h1 h2
    obtain ⟨-, a2, a3, a4⟩ := mI huv.symm h2
    rcases mem_union.mp h1 with h1 | h1
    · rcases mem_union.mp h1 with h1 | h1
      · exact a4 h1
      · rw [mem_sdiff, hP, mem_powersetCard, subset_pair_compl] at h1
        exact h1.1.1.2 a2
    · exact a3 (mI huv h1).2.1
  have hsub : F ∪ (P \ dPart F u v) ∪ (missing F r u v).image (insert u) ∪ (missing F r v u).image
    (insert v) ⊆
      (univ : Finset (Fin n)).powersetCard r := by
    refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
    · exact fun S hS => mem_powersetCard.mpr ⟨subset_univ _, hF S hS⟩
    · exact fun S hS => mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp (mem_sdiff.mp
      hS).1).2⟩
    · exact fun S hS => mem_powersetCard.mpr ⟨subset_univ _, (mI huv hS).1⟩
    · exact fun S hS => mem_powersetCard.mpr ⟨subset_univ _, (mI huv.symm hS).1⟩
  have hc := card_le_card hsub
  rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1,
    card_sdiff_of_subset hD, cI, cI, cP,
    card_powersetCard, card_univ, Fintype.card_fin] at hc
  have := card_le_card hD
  omega


end UniformEMC
