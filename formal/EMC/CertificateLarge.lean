module

public import EMC.CertificateCheck

@[expose] public section

/-! The unbounded range is evaluated at the formal input 20 + z.
Keep the four corners in separate declarations to bound kernel memory use. -/

namespace EMC.Cert.Check

open Poly
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private noncomputable def K : E := 20 + var

private theorem cornerLL : lt (F row4 K (mLo K) (wLL K)) 0 := by decide +kernel
private theorem cornerLH : lt (F row4 K (mLo K) (wLH K)) 0 := by decide +kernel
private theorem cornerHL : lt (F row4 K (mHi K) (wHL K)) 0 := by decide +kernel
private theorem cornerHH : lt (F row4 K (mHi K) (wHH K)) 0 := by decide +kernel

theorem tail : verify row4 (20+var) := by
  unfold verify
  refine Bool.and_eq_true_iff.mpr ⟨?_, cornerHH⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_, cornerHL⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_, cornerLH⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_, cornerLL⟩
  decide +kernel

end EMC.Cert.Check
