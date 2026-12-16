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

/- Adapted from LeanPool 8b871a76 Uniform/Corollary.lean.
Only the elementary comparison and reduction are retained. The split records
the membership equivalences so that extremizers can be reconstructed. -/
@[expose] public section

open Finset

namespace UniformEMC

variable {n : ℕ}

/-! ### Comparison of the two bounds -/

/-- `C(3k+2, k+1) = 2 · C(3k+2, k)` and, for `k ≥ 1`, `C(3k+3, k) = C(3k+2, k) + C(3k+2, k-1)`. -/
private lemma choose_facts {k : ℕ} (hk : 1 ≤ k) :
    (3 * k + 2).choose (k + 1) = 2 * (3 * k + 2).choose k ∧
      (3 * k + 3).choose k = (3 * k + 2).choose k + (3 * k + 2).choose (k - 1) := by
  constructor
  · have h' := Nat.choose_succ_right_eq (3 * k + 2) k
    rw [show 3 * k + 2 - k = 2 * (k + 1) by omega] at h'
    refine Nat.eq_of_mul_eq_mul_right (show 0 < k + 1 by omega) ?_
    linarith [h']
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 3 * (j + 1) + 3 = (3 * (j + 1) + 2) + 1 by ring, Nat.choose_succ_succ']
    simp only [Nat.add_sub_cancel]
    omega

/-- `n = 3r`, `r ≥ 2`: the 2-star is smaller than `C(3r-1, r)`. -/
theorem star_lt_clique {r : ℕ} (hr : 2 ≤ r) : (3 * r).choose r - (3 * r - 2).choose r < (3 *
    r - 1).choose r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [show 3 * (k + 1) = 3 * k + 2 + 1 by ring, show 3 * k + 2 + 1 - 2 = 3 * k + 1 by omega,
    show 3 * k + 2 + 1 - 1 = 3 * k + 2 by omega]
  -- C(3k+3, k+1) = C(3k+2, k) + C(3k+2, k+1), and C(3k+1, k+1) ≤ C(3k+2, k+1)
  have p1 := Nat.choose_succ_succ' (3 * k + 2) k
  have mono : (3 * k + 1).choose (k + 1) ≤ (3 * k + 2).choose (k + 1) :=
    Nat.choose_le_choose _ (by omega)
  -- it suffices that b = C(3k+2, k) < a = C(3k+1, k+1); with c = C(3k+1, k):
  -- (k+1)·a = (2k+1)·c and (2k+2)·b = (3k+2)·c
  have key : (3 * k + 2).choose k < (3 * k + 1).choose (k + 1) := by
    have h1 := Nat.choose_succ_right_eq (3 * k + 1) k
    rw [show 3 * k + 1 - k = 2 * k + 1 by omega] at h1
    have h2 := Nat.choose_mul_succ_eq (3 * k + 1) k
    rw [show 3 * k + 1 + 1 - k = 2 * k + 2 by omega, show 3 * k + 1 + 1 = 3 * k + 2 by omega] at h2
    have hc : 0 < (3 * k + 1).choose k := Nat.choose_pos (by omega)
    have hck : (3 * k + 1).choose k * 1 ≤ (3 * k + 1).choose k * k := Nat.mul_le_mul_left _ hk
    by_contra hn
    push Not at hn
    have m : (3 * k + 1).choose (k + 1) * (2 * k + 2) ≤ (3 * k + 2).choose k * (2 * k + 2) :=
      Nat.mul_le_mul_right _ hn
    nlinarith [h1, h2, m, hc, hck]
  rw [p1]
  omega

/-- `n ≥ 3r + 1`, `r ≥ 2`: the 2-star is larger than `C(3r-1, r)`. -/
theorem clique_lt_star {r : ℕ} (hr : 2 ≤ r) {n : ℕ} (hn : 3 * r + 1 ≤ n) : (3 * r - 1).choose r <
    n.choose r - (n - 2).choose r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  -- C(m+2, k+1) - C(m, k+1) = C(m+1, k) + C(m, k), which increases with m
  have p1 : (m + 2).choose (k + 1) = (m + 1).choose k + (m + 1).choose (k + 1) :=
    Nat.choose_succ_succ' (m + 1) k
  have p2 := Nat.choose_succ_succ' m k
  have mono1 : (3 * k + 3).choose k ≤ (m + 1).choose k := Nat.choose_le_choose k (by omega)
  have mono2 : (3 * k + 2).choose k ≤ m.choose k := Nat.choose_le_choose k (by omega)
  obtain ⟨f1, f2⟩ := choose_facts (show 1 ≤ k by omega)
  have pos : 0 < (3 * k + 2).choose (k - 1) := Nat.choose_pos (by omega)
  rw [show 3 * (k + 1) - 1 = 3 * k + 2 by omega, show m + 2 - 2 = m by omega]
  omega

/-! ### Theorem U1 for `r = 1` -/

/-- `r = 1`: at most two singletons, with equality exactly for the 2-stars. -/
theorem emc_one {n : ℕ} (hn : 2 ≤ n) (F : Finset (Finset (Fin n))) (hF : ∀ S ∈ F,
    #S = 1) (h : NoThreeDisjoint F) :
    #F ≤ n.choose 1 - (n - 2).choose 1 ∧ (#F = n.choose 1 - (n - 2).choose 1 ↔ ∃ u v : Fin n,
      u ≠ v ∧ F = starU 1 u v) := by
  have e : n.choose 1 - (n - 2).choose 1 = 2 := by
    rw [Nat.choose_one_right, Nat.choose_one_right]; omega
  rw [e]
  have h2 : #F ≤ 2 := by
    by_contra hc
    obtain ⟨X, hX, Y, hY, Z, hZ, n₁, n₂, n₃⟩ := two_lt_card.mp (by omega : 2 < #F)
    obtain ⟨x, rfl⟩ := card_eq_one.mp (hF X hX)
    obtain ⟨y, rfl⟩ := card_eq_one.mp (hF Y hY)
    obtain ⟨z, rfl⟩ := card_eq_one.mp (hF Z hZ)
    refine h ⟨_, hX, _, hY, _, hZ, n₁, n₂, n₃, ?_, ?_, ?_⟩ <;> rw [disjoint_singleton] <;>
      rintro rfl
    · exact n₁ rfl
    · exact n₂ rfl
    · exact n₃ rfl
  refine ⟨h2, fun hc => ?_, ?_⟩
  · obtain ⟨X, Y, hXY, rfl⟩ := card_eq_two.mp hc
    obtain ⟨u, rfl⟩ := card_eq_one.mp (hF X (by simp))
    obtain ⟨v, rfl⟩ := card_eq_one.mp (hF Y (by simp))
    refine ⟨u, v, fun huv => hXY (by rw [huv]), ?_⟩
    ext S
    rw [mem_starU, mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> simp
    · rintro ⟨hS, hu | hv⟩
      · obtain ⟨w, rfl⟩ := card_eq_one.mp hS
        rw [mem_singleton] at hu
        exact Or.inl (by rw [hu])
      · obtain ⟨w, rfl⟩ := card_eq_one.mp hS
        rw [mem_singleton] at hv
        exact Or.inr (by rw [hv])
  · rintro ⟨u, v, huv, rfl⟩
    rw [card_starU 1 huv, e]

/-! ### The reduction to the cases `n = 3r + 1` -/

/-- `(EMC₂)` for given `n` and `r`. -/
def EMC2 (n r : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin n)), (∀ S ∈ F, #S = r) → NoThreeDisjoint F →
    #F ≤ n.choose r - (n - 2).choose r

lemma last_notMem_map {m : ℕ} (T : Finset (Fin m)) : Fin.last m ∉ T.map Fin.castSuccEmb :=
    by
  intro hm
  obtain ⟨a, _, ha⟩ := mem_map.mp hm
  exact Fin.castSucc_ne_last a ha

lemma castSucc_mem_map {m : ℕ} {a : Fin m} {T : Finset (Fin m)} :
    Fin.castSucc a ∈ T.map Fin.castSuccEmb ↔ a ∈ T :=
  mem_map' Fin.castSuccEmb

lemma exists_map_eq {m : ℕ} {T' : Finset (Fin (m + 1))} (h : Fin.last m ∉ T') :
    ∃ T : Finset (Fin m), T.map Fin.castSuccEmb = T' := by
  refine ⟨univ.filter fun a => Fin.castSucc a ∈ T', ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hy
    exact (mem_filter.mp ha).2
  · intro hy
    obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun e => h (e ▸ hy))
    exact castSucc_mem_map.mpr (mem_filter.mpr ⟨mem_univ _, hy⟩)

/-- Counting the members of `F` of one kind by an injective map. -/
private lemma card_part {m : ℕ} (F : Finset (Finset (Fin (m + 1))))
    (e : Finset (Fin m) → Finset (Fin (m + 1))) (he : Function.Injective e)
    (P : Finset (Fin (m + 1)) → Prop) [DecidablePred P] (h1 : ∀ T, P (e T))
    (h2 : ∀ T', P T' → ∃ T, e T = T') : #(univ.filter fun T => e T ∈ F) = #(F.filter P) := by
  rw [← card_map ⟨e, he⟩]
  congr 1
  ext T'
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨hT, h1 T⟩
  · rintro ⟨hT', hP⟩
    obtain ⟨T, rfl⟩ := h2 T' hP
    exact ⟨T, hT', rfl⟩

/-- **Splitting off the last point.**  Let `F` be a shifted family of `r`-subsets of `[m+1]`
without three pairwise disjoint members, with `3r ≤ m + 1`. The members avoiding the last point
and the members containing it with that point removed form two families on `[m]`, of ranks
`r` and `r-1` respectively. Neither family has three pairwise disjoint members. -/
theorem split_last {m r : ℕ} (hr : 1 ≤ r) (hm : 3 * r ≤ m + 1) {F : Finset (Finset (Fin (m + 1)))}
    (hF : ∀ S ∈ F, #S = r)
    (h : NoThreeDisjoint F) (hs : Shifted F) :
    ∃ G₀ G₁ : Finset (Finset (Fin m)), #F = #G₀ + #G₁ ∧ (∀ S ∈ G₀, #S = r) ∧ NoThreeDisjoint G₀ ∧
      (∀ S ∈ G₁, #S = r - 1) ∧ NoThreeDisjoint G₁ ∧
      (∀ T, T ∈ G₀ ↔ T.map Fin.castSuccEmb ∈ F) ∧
      (∀ T, T ∈ G₁ ↔ insert (Fin.last m) (T.map Fin.castSuccEmb) ∈ F) := by
  classical
  have h0 : ∀ S ∈ F, S.Nonempty := fun S hS => card_pos.mp (by rw [hF S hS]; omega)
  have inj₁ : Function.Injective fun T : Finset (Fin m) =>
      insert (Fin.last m) (T.map Fin.castSuccEmb) := by
    intro T₁ T₂ e
    have := congrArg (fun S => S.erase (Fin.last m)) e
    simp only [erase_insert (last_notMem_map _)] at this
    exact map_injective _ this
  have size : ∀ T : Finset (Fin m), insert (Fin.last m) (T.map Fin.castSuccEmb) ∈ F →
      #T = r - 1 := by
    intro T hT
    have := hF _ hT
    rw [card_insert_of_notMem (last_notMem_map T), card_map] at this
    omega
  refine ⟨univ.filter fun T => T.map Fin.castSuccEmb ∈ F,
    univ.filter fun T => insert (Fin.last m) (T.map Fin.castSuccEmb) ∈ F, ?_, ?_, ?_, ?_, ?_, by simp, by simp⟩
  · have c₀ : #(univ.filter fun T : Finset (Fin m) => T.map Fin.castSuccEmb ∈ F) =
        #(F.filter fun T' => ¬ Fin.last m ∈ T') :=
      card_part F (fun T => T.map Fin.castSuccEmb) (map_injective _) _
        last_notMem_map (fun _ hT' => exists_map_eq hT')
    have c₁ : #(univ.filter fun T : Finset (Fin m) =>
        insert (Fin.last m) (T.map Fin.castSuccEmb) ∈ F) =
        #(F.filter fun T' => Fin.last m ∈ T') := by
      refine card_part F _ inj₁ _ (fun T => mem_insert_self _ _) (fun T' hT' => ?_)
      obtain ⟨T, hT⟩ := exists_map_eq (notMem_erase (Fin.last m) T')
      exact ⟨T, by simp only [hT, insert_erase hT']⟩
    have := card_filter_add_card_filter_not (s := F) (fun T' => Fin.last m ∈ T')
    rw [c₀, c₁]
    omega
  · intro T hT
    have := hF _ (mem_filter.mp hT).2
    rwa [card_map] at this
  · rintro ⟨X, hX, Y, hY, Z, hZ, n₁, n₂, n₃, d₁, d₂, d₃⟩
    simp only [mem_filter, mem_univ, true_and] at hX hY hZ
    exact h ⟨_, hX, _, hY, _, hZ, (map_injective _).ne n₁, (map_injective _).ne n₂,
      (map_injective _).ne n₃,
      (disjoint_map _).mpr d₁, (disjoint_map _).mpr d₂, (disjoint_map _).mpr d₃⟩
  · exact fun T hT => size T (mem_filter.mp hT).2
  · rintro ⟨X, hX, Y, hY, Z, hZ, -, -, -, d₁, d₂, d₃⟩
    simp only [mem_filter, mem_univ, true_and] at hX hY hZ
    -- two points of `[m]` outside `X ∪ Y ∪ Z`
    have hU : 1 < #(univ \ (X ∪ Y ∪ Z)) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have := card_union_le (X ∪ Y) Z
      have := card_union_le X Y
      have := size X hX
      have := size Y hY
      have := size Z hZ
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hU
    simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or] at hp hq
    -- shifting the last point of the second and third set to `p` and `q`
    have shiftTo : ∀ (a : Fin m) (T : Finset (Fin m)), a ∉ T →
      insert (Fin.last m) (T.map Fin.castSuccEmb) ∈ F →
        insert (Fin.castSucc a) (T.map Fin.castSuccEmb) ∈ F := by
      intro a T ha hT
      have := hs _ hT (Fin.castSucc a) (Fin.last m) (Fin.castSucc_lt_last a) (mem_insert_self _ _)
        (by
          rw [mem_insert, not_or]
          exact ⟨Fin.castSucc_ne_last a, fun e => ha (castSucc_mem_map.mp e)⟩)
      rwa [erase_insert (last_notMem_map T)] at this
    have sY := shiftTo p Y hp.1.2 hY
    have sZ := shiftTo q Z hq.2 hZ
    refine h.elim h0 hX sY sZ ?_ ?_ ?_
    · refine disjoint_insert_left.mpr ⟨?_, disjoint_insert_right.mpr
        ⟨fun e => hp.1.1 (castSucc_mem_map.mp e), (disjoint_map _).mpr d₁⟩⟩
      rw [mem_insert, not_or]
      exact ⟨(Fin.castSucc_ne_last p).symm, last_notMem_map Y⟩
    · refine disjoint_insert_left.mpr ⟨?_, disjoint_insert_right.mpr
        ⟨fun e => hq.1.1 (castSucc_mem_map.mp e), (disjoint_map _).mpr d₂⟩⟩
      rw [mem_insert, not_or]
      exact ⟨(Fin.castSucc_ne_last q).symm, last_notMem_map Z⟩
    · refine disjoint_insert_left.mpr ⟨?_, disjoint_insert_right.mpr
        ⟨fun e => hq.1.2 (castSucc_mem_map.mp e), (disjoint_map _).mpr d₃⟩⟩
      rw [mem_insert, not_or]
      exact ⟨fun e => hpq (Fin.castSucc_injective _ e), fun e => hp.2 (castSucc_mem_map.mp e)⟩

/-- **One step of the reduction**: for `r ≥ 2` and `n = m + 1 ≥ 3r`, `(EMC₂)` for `(m, r)` and
`(m, r - 1)` implies `(EMC₂)` for `(m + 1, r)`. -/
theorem emc2_step {m r : ℕ} (hr : 2 ≤ r) (hm : 3 * r ≤ m + 1)
    (h₀ : EMC2 m r) (h₁ : EMC2 m (r - 1)) : EMC2 (m + 1) r := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  intro F
  refine shift_induction (P := fun A => (∀ S ∈ A, #S = s + 1) → NoThreeDisjoint A →
    #A ≤ (k + 2 + 1).choose (s + 1) - (k + 2 + 1 - 2).choose (s + 1)) ?_ ?_ F
  · intro A hs hA h
    obtain ⟨G₀, G₁, hc, s₀, n₀, s₁, n₁, _⟩ := split_last (by omega) hm hA h hs
    have b₀ : #G₀ ≤ (k + 2).choose (s + 1) - k.choose (s + 1) := h₀ G₀ s₀ n₀
    have b₁ : #G₁ ≤ (k + 2).choose s - k.choose s := h₁ G₁ s₁ n₁
    have p1 : (k + 2 + 1).choose (s + 1) = (k + 2).choose s + (k + 2).choose (s + 1) :=
      Nat.choose_succ_succ' _ _
    have p2 : (k + 1).choose (s + 1) = k.choose s + k.choose (s + 1) := Nat.choose_succ_succ' _ _
    have m1 : k.choose s ≤ (k + 2).choose s := Nat.choose_le_choose _ (by omega)
    have m2 : k.choose (s + 1) ≤ (k + 2).choose (s + 1) := Nat.choose_le_choose _ (by omega)
    change #A ≤ (k + 2 + 1).choose (s + 1) - (k + 1).choose (s + 1)
    omega
  · intro A i j _ ih hA h
    have := ih (sized_shift hA) (h.shift i j)
    rwa [card_shift] at this

/-- `(EMC₂)` for `r = 1`. -/
lemma emc2_one {n : ℕ} (hn : 2 ≤ n) : EMC2 n 1 := fun F hF h => (emc_one hn F hF h).1

/-- **The reduction**: if `(EMC₂)` holds for all `r ≥ 1` and `n = 3r + 1`, then it holds for all
`r ≥ 1` and `n ≥ 3r + 1`. -/
theorem emc2_of_diagonal (hd : ∀ r ≥ 1, EMC2 (3 * r + 1) r) : ∀ r ≥ 1, ∀ n ≥ 3 * r + 1,
    EMC2 n r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact fun n hn => emc2_one (by omega)
  | succ r hr ih =>
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hd (r + 1) (by omega)
    | succ n hn ihn => exact emc2_step (by omega) (by omega) ihn (ih n (by omega))

end UniformEMC
