-- Modified by Javi Lopez, December 2026. Based on wispiANt/lean-proofs at 028de0c.
-- Adapted for Lean 4.33.1 or for the restricted matching bound. See THIRD-PARTY-NOTICES.md.
module

/- Modified for a positive cardinality deficit, 16 December 2026.
   Derived from wispiANt, erdos-matching-three, commit 028de0c,
   file EMC/Certificate.lean. Licensed under Apache-2.0. -/

public import EMC.CertificateLarge
public import Mathlib.Tactic.NormNum
import all Mathlib.Data.Real.Basic

@[expose] public section

/-! The eight strict scalar checks and auxiliary signs.
For ranks 10 through 19 we substitute integers. For the last range we
substitute 20 + z and check positive constants and nonnegative higher
coefficients. The kernel checks both the cancellations and the signs. -/

namespace EMC.Cert

open Poly Check

noncomputable section

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private def row (k : ℕ) : Row :=
  if k < 4 then row1 else if k < 8 then row2 else if k < 20 then row3 else row4

private def embed (k : ℕ) : E := OfNat.ofNat k

private theorem row_matches (k : ℕ) (z : ℝ) : Matches (row k) z k := by
  constructor <;>
    simp only [row, Cert.x, Cert.b, Cert.j, Cert.ℓ, Cert.τ, Cert.u, Cert.C, entry, Nat.cast_lt_ofNat] <;>
    split_ifs <;> rfl

private theorem small_check :
    (List.range 10).all (fun n => verify (row (n+10)) (embed (n+10))) = true := by
  decide +kernel

private theorem small (k : ℕ) (h₁ : 10 ≤ k) (h₂ : k < 20) : Signs k := by
  have h := List.all_eq_true.mp small_check (k-10) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel h₁] at h
  exact verify_sound (le_refl 0) (row_matches k 0) h

private theorem large (k : ℕ) (h : 20 ≤ k) (hcheck : verify row4 (20+var)) : Signs k := by
  let z : ℝ := k - 20
  have hz : 0 ≤ z := sub_nonneg.mpr (by exact_mod_cast h)
  have he : (20+var : E).val z = k := add_sub_cancel _ _
  have hr : row k = row4 := by simp [row, show ¬k < 4 by omega, show ¬k < 8 by omega, not_lt.mpr h]
  have hm : Matches row4 z ((20+var : E).val z) := by rw [he, ←hr]; exact row_matches k z
  rw [←he]
  exact verify_sound hz hm hcheck

/-- All strict inequalities required by the complementary square test. -/
theorem signs (k : ℕ) (hk : 10 ≤ k) : Signs k := by
  by_cases h : k < 20
  · exact small k hk h
  · exact large k (le_of_not_gt h) Check.tail

end

end EMC.Cert
