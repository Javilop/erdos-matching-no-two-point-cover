-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

/- Modified for a positive cardinality deficit, 16 December 2026.
   Derived from wispiANt, erdos-matching-three, commit 028de0c,
   file EMC/Marked.lean. Licensed under Apache-2.0. -/

public import EMC.MarkedCount
public import EMC.MarkedScalar
public import EMC.SpectralMixed

@[expose] public section

/-! The first two labels of a shifted family. -/

namespace EMC
open Finset UniformEMC

namespace Marked

variable {n k : ℕ} {i j : Fin n} {F : Finset (Finset (Fin n))}

/-- Pair two disjoint (k−1)-sets, assigning a different mark to each.
At least one of the two extensions is missing. -/
lemma disjoint_test (hnt : NoThree F) (hij : i ≠ j) {X : Finset (Fin n)}
    (hX : X ∈ F) (hsub : X ⊆ ground i j) {A B : Finset (Fin n)}
    (ha : A ⊆ ground i j \ X) (hb : B ⊆ (ground i j \ X) \ A) :
    1 ≤ miss F i A + miss F j B := by
  obtain ⟨hi, hj⟩ := subset_pair_compl.mp hsub
  have hia : j ∉ A := (subset_pair_compl.mp (ha.trans sdiff_subset)).2
  have hib : i ∉ B := (subset_pair_compl.mp ((hb.trans sdiff_subset).trans sdiff_subset)).1
  have hd : ¬(insert i A ∈ F ∧ insert j B ∈ F) := by
    rintro ⟨hA, hB⟩
    refine hnt ⟨X, hX, insert i A, hA, insert j B, hB, ?_, ?_, ?_⟩
    · rw [disjoint_left]
      intro x hx h
      rcases mem_insert.mp h with rfl|h
      · contradiction
      exact (mem_sdiff.mp (ha h)).2 hx
    · rw [disjoint_left]
      intro x hx h
      rcases mem_insert.mp h with rfl|h
      · contradiction
      exact (mem_sdiff.mp (mem_sdiff.mp (hb h)).1).2 hx
    · rw [disjoint_left]
      intro x hx h
      rcases mem_insert.mp h with rfl|h
      · simp [hij.symm, hia] at hx
      rcases mem_insert.mp hx with rfl|hx
      · contradiction
      exact (mem_sdiff.mp (hb h)).2 hx
  by_cases hA : insert i A ∈ F <;> by_cases hB : insert j B ∈ F <;>
    simp [miss, ind, hA, hB] at hd ⊢

lemma disjoint_mean (hnt : NoThree F) (hij : i ≠ j)
    (hg : (ground i j).card = 3*k-1) {X : Finset (Fin n)}
    (hX : X ∈ layer k (ground i j)) (h : ind F X = 1) :
    1/2 ≤ avg (layer (k-1) (ground i j \ X)) (R F i j) := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hX
  have hF : X ∈ F := by simpa [ind] using h
  let S := ground i j \ X
  have hcard : k-1 + (k-1) ≤ S.card := by
    dsimp [S]
    rw [card_sdiff_of_subset hs]
    omega
  have hn : (layer (k-1) S).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hp : 1 ≤ avg (layer (k-1) S) (fun A =>
      miss F i A + avg (layer (k-1) (S \ A)) (miss F j)) := by
    rw [← avg_const hn 1]
    apply avg_mono
    intro A hA
    obtain ⟨ha, hcA⟩ := mem_powersetCard.mp hA
    have hnA : (layer (k-1) (S \ A)).Nonempty := by
      apply powersetCard_nonempty.mpr
      rw [card_sdiff_of_subset ha]
      omega
    rw [← avg_const hnA 1, ← avg_const hnA (miss F i A), ← avg_add]
    exact avg_mono fun B hB => disjoint_test hnt hij hF hs ha (mem_powersetCard.mp hB).1
  rw [avg_add, avg_disj_marginal S _ _ hcard] at hp
  rw [mean_R]
  change 1/2 ≤ (avg (layer (k-1) S) _ + avg (layer (k-1) S) _) / 2
  linarith only [hp]

/-- Any (k−1)-subset of a successful unmarked set extends by either mark. -/
lemma inside_mean (hk : 3 ≤ k) (hshift : Shifted F) (hi : i.val = 0) (hj : j.val = 1)
    {X : Finset (Fin n)} (hX : X ∈ layer k (ground i j)) (h : ind F X = 1) :
    avg (layer (k-1) X) (R F i j) = 0 := by
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hX
  obtain ⟨hni, hnj⟩ := subset_pair_compl.mp hs
  have hF : X ∈ F := by simpa [ind] using h
  rw [avg]
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro A hA
  obtain ⟨ha, hcA⟩ := mem_powersetCard.mp hA
  have hl : A ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨ha, by
    rintro rfl
    omega⟩
  obtain ⟨x, hx, hax⟩ := exists_of_ssubset hl
  have he : X.erase x = A := by
    symm
    exact eq_of_subset_of_card_le (subset_erase.mpr ⟨ha,hax⟩)
      (by rw [card_erase_of_mem hx, hc, hcA])
  have hxi : x ≠ i := by rintro rfl; contradiction
  have hxj : x ≠ j := by rintro rfl; contradiction
  have hi' := hshift X hF i x (by omega) hx hni
  have hj' := hshift X hF j x (by omega) hx hnj
  rw [he] at hi' hj'
  simp [R, miss, ind, hi', hj']

lemma gaps (hshift : Shifted F) (hij : i < j) (k : ℕ) :
    let S := layer (k-1) (ground i j)
    let x := (avg S (miss F j) - avg S (miss F i)) / 4
    let r := avg S (R F i j)
    0 ≤ x ∧ x ≤ r/2 ∧ avg S (fun X => (R F i j X)^2) = r - x := by
  intro S x r
  have h : ∀ X ∈ S, miss F i X ≤ miss F j X ∧
      (R F i j X)^2 = R F i j X - (1/4) * (miss F j X - miss F i X) := by
    intro X hX
    obtain ⟨hi, hj⟩ := subset_pair_compl.mp (mem_powersetCard.mp hX).1
    have hs : insert j X ∈ F → insert i X ∈ F := by
      intro ht
      simpa [erase_insert hj] using hshift _ ht i j hij (mem_insert_self _ _)
        (by simp [hij.ne, hi])
    by_cases hj' : insert j X ∈ F
    · simp [R, miss, ind, hj', hs hj']
    by_cases hi' : insert i X ∈ F <;> norm_num [R, miss, ind, hi', hj']
  have h₀ : 0 ≤ avg S (miss F i) := by
    rw [avg, sum_miss]
    positivity
  refine ⟨div_nonneg (sub_nonneg.mpr (avg_mono fun X hX => (h X hX).1)) (by norm_num), ?_, ?_⟩
  · dsimp [r,x]
    rw [mean_R]
    linarith only [h₀]
  · rw [avg_congr (fun X hX => (h X hX).2), avg_sub, avg_mul_left, avg_sub]
    dsimp [r,x]
    ring

lemma mixed_variance {α : Type*} [DecidableEq α] {s : Finset α}
    (hk : 3 ≤ k) (hs : s.card = 3*k-1)
    {r x a : ℝ} (ha : a = (k:ℝ)/(4*(2*k-1))) {f : Finset α → ℝ}
    (hr : avg (layer (k-1) s) f = r)
    (hx : avg (layer (k-1) s) (fun X => (f X)^2) = r - x) :
    avg (layer k s) (fun X => (avg (layer (k-1) (s \ X)) f +
      a * avg (layer (k-1) X) f - (1+a)*r)^2) ≤
      (3*a)^2 * (((k:ℝ)-1)*(2*k-1)/(2*k^2)) * (r-x-r^2) := by
  have hs' : (layer (k-1) s).Nonempty := powersetCard_nonempty.mpr (by omega)
  let g := fun X => f X - r
  have hg : avg (layer (k-1) s) g = 0 := by
    simp only [g, avg_sub, hr, avg_const hs', sub_self]
  have hg2 : avg (layer (k-1) s) (fun X => (g X)^2) = r-x-r^2 := by
    simp only [g, sub_sq, avg_add, avg_sub, avg_mul_left, avg_mul_right, hr, avg_const hs', hx]
    ring
  subst a
  rw [← hg2]
  refine le_trans (le_of_eq ?_) (mixed_bound hk hs g hg)
  apply avg_congr
  intro X hX
  obtain ⟨h₁, h₂⟩ := mem_powersetCard.mp hX
  have h₃ : (layer (k-1) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  have h₄ : (layer (k-1) (s \ X)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_sdiff_of_subset h₁]; omega)
  simp only [g, avg_sub, avg_const h₃, avg_const h₄]
  ring

end Marked

open Marked in
/-- The first two coefficients cannot simultaneously be large when a
shifted family of the target size contains a member avoiding both marks. -/
theorem marked_pair {n k : ℕ} (hn : n = 3*k+1) (hk : 3 ≤ k)
    {F : Finset (Finset (Fin n))} (hs : ∀ X ∈ F, X.card = k) (hnt : NoThree F)
    (hshift : UniformEMC.Shifted F)
    {G : Finset (Finset (Fin n))} (hGF : G ⊆ F) (havg : avg (layer k univ) (ind G) = Cert.a k)
    {loss : ℕ} (hcard : n.choose k ≤ F.card + (n-2).choose k + loss)
    (ht : (loss:ℝ) / (n-2).choose k ≤ Cert.ε k) (hp : Cert.ε k ≤ 1/200) {i j : Fin n}
    (hi : i.val = 0) (hj : j.val = 1) (hd : (UniformEMC.dPart F i j).Nonempty)
    (hbig : 2*loss ≤ (UniformEMC.dPart F i j).card) :
    (17 * coeff k (ind G) i + 8 * coeff k (ind G) j) / 25 ≤ Cert.M k := by
  have hij : i < j := by omega
  let s := ground i j
  have hg : s.card = 3*k-1 := by rw [show s.card = _ from ground_card hij.ne]; omega
  let a := (k:ℝ)/(4*(2*k-1))
  let r := avg (layer (k-1) s) (R F i j)
  let x := (avg (layer (k-1) s) (miss F j) - avg (layer (k-1) s) (miss F i))/4
  have he := outside_pos hn hk hs hij.ne hd
  have hre := mean_le_outside hn hk hs hcard hij.ne
  obtain ⟨hx, hxr, hv⟩ := gaps hshift hij k
  have hm : avg (layer k s) (fun X => avg (layer (k-1) (s \ X)) (R F i j) +
      a * avg (layer (k-1) X) (R F i j)) = (1+a)*r := by
    rw [avg_add, avg_mul_left, avg_disj_marginal s k (k-1) (by omega),
      avg_inc_marginal (by omega : k ≤ s.card) (by omega : k-1 ≤ k)]
    dsimp [r]
    ring
  let δ : ℝ := (loss:ℝ)/(n-2).choose k
  have hh : 2*δ ≤ avg (layer k (ground i j)) (ind F) := by
    rw [avg, Marked.sum_outside hs, layer, card_powersetCard, ground_card hij.ne]
    unfold δ
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hbig) (by positivity)
  have hz : 1/6 - 7/4*δ ≤ r - 18*x/25 := by
    refine marked_scalar (T := ind F) (k0 := fun X => avg (layer (k-1) (s \ X)) (R F i j))
      (I := fun X => avg (layer (k-1) X) (R F i j)) hk (a := a) rfl ?_
      (fun X => disjoint_mean hnt hij.ne hg) (fun X => inside_mean hk hshift hi hj)
      rfl he (show 0 ≤ δ by unfold δ; positivity) (ht.trans hp) hh hre hx hxr hm (mixed_variance hk hg rfl rfl hv)
    intro X _
    simp only [ind]
    split <;> simp
  have hc₁ := coeff_cap hn hk hij.ne havg
  have hc₂ := coeff_cap hn hk hij.ne.symm havg
  rw [show ground j i = ground i j by unfold ground; rw [pair_comm]] at hc₂
  dsimp [r,x,s] at hz
  rw [mean_R] at hz
  have hmono (t : Fin n) : avg (layer (k-1) (ground i j)) (miss F t) ≤
      avg (layer (k-1) (ground i j)) (miss G t) := by
    apply avg_mono
    intro X _
    by_cases h : insert t X ∈ G
    · simp [miss, ind, h, hGF h]
    · by_cases h' : insert t X ∈ F <;> simp [miss, ind, h, h']
  unfold Cert.M
  have hdle : δ ≤ Cert.ε k := ht
  linarith only [hc₁,hc₂,hz,hmono i,hmono j,hdle]

end EMC
