-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

/- Modified for a positive cardinality deficit, 16 December 2026.
   Derived from wispiANt, erdos-matching-three, commit 028de0c,
   file EMC/Square.lean. Licensed under Apache-2.0. -/

public import EMC.Certificate
public import EMC.SquarePointwise
public import EMC.SquareScalar

@[expose] public section

/-! The square-test contradiction on any finite layer satisfying the
critical-layer spectral, coefficient and moment estimates. -/

namespace EMC
open Cert

set_option maxHeartbeats 500000 in
private lemma Square.terms_le {k m w U₂ YL Q₃ Q₄ : ℝ} (sg : Signs k)
    (hU₂ : U₂ ≤ B2 k m w) (hYL : d k * w ≤ YL)
    (ht : P3 k * Q₃ + P4 k * Q₄ ≤ (P3 k * M k + P4 k * (M k)^2) * w) :
    Square.terms k U₂ (c k) (a k) 0 w (H3 k * Q₃) (H22 k * w ^ 2 + H4 k * Q₄)
      w w m YL ((c k + d k * a k) * w + (1 + d k) * (H3 k * Q₃)) ≤ F k m w := by
  have hR := sg.R_pos
  unfold Square.terms F
  unfold P3 P4 at ht ⊢
  linear_combination hU₂ + 6 * R k * hYL + ht

/-- The spectral estimates, swap inequalities, marked-pair bound and moments
at the critical density violate the sum-of-squares inequality. -/
theorem square_contradiction {α ι : Type*} [Fintype ι] {A : Finset α} {G U L : α → ℝ}
    {k : ℕ} {m w : ℝ} {coeff : ι → ℝ} {i j : ι} (hk : 10 ≤ k) (hA : A.Nonempty)
    (hG01 : ∀ x ∈ A, G x = 0 ∨ G x = 1) (hY : ∀ x ∈ A, 0 ≤ G x * U x)
    (hG : avg A G = a k) (hU : avg A U = c k) (hL : avg A L = 0)
    (hL2 : avg A (fun x => L x ^ 2) = w) (hGL : avg A (fun x => G x * L x) = w)
    (hUL : avg A (fun x => U x * L x) = w) (hm : avg A (fun x => G x * U x) = m)
    (hYL : d k * w ≤ avg A (fun x => G x * U x * L x))
    (hproj : avg A (fun x => (U x + d k * G x) * L x ^ 2) =
      (c k + d k * a k) * w + (1 + d k) * avg A (fun x => L x ^ 3))
    (hU2 : avg A (fun x => U x ^ 2) ≤ B2 k m w) (hw : w = κ k * ∑ r, coeff r ^ 2)
    (hL3 : avg A (fun x => L x ^ 3) = H3 k * (κ k * ∑ r, coeff r ^ 3))
    (hL4 : avg A (fun x => L x ^ 4) = H22 k * w ^ 2 + H4 k * (κ k * ∑ r, coeff r ^ 4))
    (hij : coeff j ≤ coeff i) (hrest : ∀ r, r ≠ i → coeff r ≤ coeff j)
    (hpair : (17 * coeff i + 8 * coeff j) / 25 ≤ M k) (hweight : κ k * coeff i ^ 2 ≤ B1 k m)
    (hmLo : mLo k ≤ m) (hmHi : m ≤ mHi k) (hwLo : wLo k m ≤ w) (hwHi : w ≤ wHi k m) : False := by
  have sg := signs k hk
  have hK : 0 ≤ κ k := by unfold κ; positivity
  have hbound : 25 * (κ k * coeff i ^ 2) ≤ 17 * w :=
    (mul_le_mul_of_nonneg_left hweight (by norm_num : (0:ℝ) ≤ 25)).trans
      (Square.weight sg hmLo hmHi hwLo).le
  have h3 := Square.cubic hK hw hij hrest hpair hbound
  have ht := Square.tangent sg hK hw h3
  have hpos := Square.expectation (L := L) sg hA hG01 hY
  rw [hG, hU, hL, hGL, hUL, hm, hL2, hproj, hL3, hL4] at hpos
  exact (Square.negative sg hmLo hmHi hwLo hwHi).not_ge
    (hpos.trans (Square.terms_le sg hU2 hYL ht))

end EMC
