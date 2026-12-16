-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

/- Modified for a positive cardinality deficit, 16 December 2026.
   Derived from wispiANt, erdos-matching-three, commit 028de0c,
   file EMC/Complement.lean. Licensed under Apache-2.0. -/

public import EMC.Basic
public import EMC.CertificateDefs
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public section

/-! At the critical rank, the successful rows disjoint from a successful row form an
intersecting family. Relabel its support to apply the finite Erdős–Ko–Rado theorem. -/

namespace EMC
open Finset

variable {α : Type*} [DecidableEq α]

private theorem ekr_on_finset {s : Finset α} {k : ℕ} (hs : s.card = 2*k+1)
    {F : Finset (Finset α)} (hF : F ⊆ layer k s)
    (h : ∀ A ∈ F, ∀ B ∈ F, ¬Disjoint A B) :
    F.card ≤ (2*k).choose (k-1) := by
  let e : s ≃ Fin (2*k+1) := Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs)
  let f (i : α) := if hi : i ∈ s then e ⟨i,hi⟩ else 0
  have hf : Set.InjOn f ↑s := by
    intro i hi j hj hij
    change i ∈ s at hi
    change j ∈ s at hj
    simp only [f, dif_pos hi, dif_pos hj] at hij
    exact congrArg Subtype.val (e.injective hij)
  have hsub : ∀ A ∈ F, A ⊆ s := fun A hA => (mem_powersetCard.mp (hF hA)).1
  have hmap : Set.InjOn (image f) ↑F := by
    intro A hA B hB
    exact (image_eq_image_iff_of_injOn hf (hsub A hA) (hsub B hB)).mp
  let G := F.image (image f)
  have hint : (↑G : Set (Finset (Fin (2*k+1)))).Intersecting := by
    intro A hA B hB hd
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hB
    apply h X hX Z hZ
    exact disjoint_left.mpr fun i hi hj =>
      disjoint_left.mp hd (mem_image_of_mem f hi) (mem_image_of_mem f hj)
  have hsize : (↑G : Set (Finset (Fin (2*k+1)))).Sized k := by
    intro A hA
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
    rw [card_image_of_injOn (hf.mono (coe_subset.mpr (hsub X hX)))]
    exact (mem_powersetCard.mp (hF hX)).2
  simpa [G, card_image_of_injOn hmap] using erdos_ko_rado hint hsize (by omega)

private theorem avg_ind_ratio (s : Finset α) (k : ℕ) (F : Finset (Finset α)) :
    avg (layer k s) (ind F) = (((layer k s).filter (· ∈ F)).card : ℝ) / s.card.choose k := by
  unfold avg ind layer
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]

private theorem ekr_ratio {k : ℕ} (hk : 0 < k) :
    ((2*k).choose (k-1) : ℝ) / (2*k+1).choose k = Cert.ρ k := by
  have h := Nat.add_one_mul_choose_eq (2*k) (k-1)
  rw [Nat.sub_add_cancel hk] at h
  have hp : ((2*k+1).choose k : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos (show k ≤ 2*k+1 by omega)).ne'
  rw [Cert.ρ, div_eq_div_iff hp (by positivity), mul_comm, mul_comm (k:ℝ)]
  exact_mod_cast h

variable [Fintype α]

theorem K_le_rho_of_mem {k : ℕ} (hk : 0 < k) (hn : Fintype.card α = 3*k+1)
    {F : Finset (Finset α)} (h : NoThree F)
    {X : Finset α} (hX : X ∈ layer k univ) (hx : X ∈ F) :
    K k univ (ind F) X ≤ Cert.ρ k := by
  let s := univ \ X
  let T := (layer k s).filter (· ∈ F)
  have hs : s.card = 2*k+1 := by
    rw [show s = univ \ X from rfl, card_sdiff_of_subset (subset_univ X), card_univ,
      hn, (mem_powersetCard.mp hX).2]
    omega
  have hd : ∀ A ∈ T, Disjoint X A := by
    intro A hA
    have hAs := (mem_powersetCard.mp (mem_filter.mp hA).1).1
    exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (hAs hj)).2 hi
  have hcard : T.card ≤ (2*k).choose (k-1) := by
    apply ekr_on_finset hs (filter_subset _ _)
    exact fun A hA B hB hab => h ⟨X,hx,A,(mem_filter.mp hA).2,B,(mem_filter.mp hB).2,
      hd A hA,hd B hB,hab⟩
  rw [K, avg_ind_ratio, hs, ← ekr_ratio hk]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem Y_nonneg {k : ℕ} (hk : 0 < k) (hn : Fintype.card α = 3*k+1)
    {F : Finset (Finset α)} (h : NoThree F) (X : Finset α) (hX : X ∈ layer k univ) :
    0 ≤ ind F X * U k (ind F) X := by
  by_cases hx : X ∈ F
  · have hi : ind F X = 1 := by simp [ind, hx]
    rw [hi, one_mul, U, sub_nonneg, div_le_iff₀ (by positivity), one_mul]
    exact K_le_rho_of_mem hk hn h hX hx
  · simp [ind, hx]

/-- Target cardinality after trimming at the pair density. -/
theorem pair_density {k : ℕ} (hk : 0 < k) :
    ((((3*k+1).choose k : ℝ) - (1+Cert.ε k) * (3*k+1-2).choose k) / (3*k+1).choose k) =
      Cert.a k := by
  have h₁ : ((3*k).choose k : ℝ) * (3*k+1 : ℝ) =
      ((3*k+1).choose k : ℝ) * (2*k+1 : ℝ) := by
    have h := Nat.choose_mul_succ_eq (3*k) k
    rw [show 3*k+1-k = 2*k+1 by omega] at h
    exact_mod_cast h
  have h₂ : ((3*k+1-2).choose k : ℝ) * (3*k : ℝ) =
      ((3*k).choose k : ℝ) * (2*k : ℝ) := by
    have h := Nat.choose_mul_succ_eq (3*k+1-2) k
    rw [show 3*k+1-2+1 = 3*k by omega, show 3*k-k = 2*k by omega] at h
    exact_mod_cast h
  have h₃ : ((3*k+1-2).choose k : ℝ) * 3 = ((3*k).choose k : ℝ) * 2 := by
    apply mul_right_cancel₀ (show (k : ℝ) ≠ 0 by positivity)
    linear_combination h₂
  have hp : ((3*k+1).choose k : ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos (show k ≤ 3*k+1 by omega)).ne'
  rw [Cert.a,
    div_eq_div_iff hp (by positivity)]
  linear_combination -2*(1+Cert.ε k)*h₁ - (3*(k:ℝ)+1)*(1+Cert.ε k)*h₃

theorem avg_ind_critical {k : ℕ} (hk : 0 < k) (hn : Fintype.card α = 3*k+1)
    {F : Finset (Finset α)} (hF : F ⊆ layer k univ)
    (hcard : (F.card : ℝ) = (Fintype.card α).choose k - (1+Cert.ε k) * (Fintype.card α - 2).choose k) :
    avg (layer k univ) (ind F) = Cert.a k := by
  have he : (layer k univ).filter (· ∈ F) = F := by
    ext X
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => hF hx))
  rw [avg_ind_ratio, he, card_univ, hcard, hn, pair_density hk]

end EMC
