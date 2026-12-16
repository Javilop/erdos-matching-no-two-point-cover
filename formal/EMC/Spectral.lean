module

public import EMC.SpectralProj

@[expose] public section

/-! # Spectral estimates for the square test -/

open Finset
noncomputable section
namespace EMC
open Cert Spec

private theorem spectral_scalar {k : ℕ} (hk : 3 ≤ k) (m w u : ℝ)
    (h : -d k * (v k - w) ≤ m - c k * a k - w ∧
      m - c k * a k - w ≤ t k * (v k - w) ∧
      u - c k * c k - w ≤ (t k - d k) * (m - c k * a k - w) + d k * t k * (v k - w)) :
    wLo k m ≤ w ∧ w ≤ wHi k m ∧ u ≤ B2 k m w := by
  have hr : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hd : 0 < d k := div_pos (by linarith) (by positivity)
  have hd' : d k < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ht : t k < 1 := by
    rw [t, div_lt_one (by linarith)]
    linarith [mul_lt_mul_of_pos_right hd' (by linarith : 0 < (k:ℝ)-2)]
  rw [wLo, wHi, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith), B2]
  exact ⟨by linarith only [h.2.1], by linarith only [h.1], by linarith only [h.2.2]⟩

/-- All spectral inputs from §2 and the vanishing quadratic component used in §5. -/
theorem spectral_bounds {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}
    (hk : 3 ≤ k) (hn : Fintype.card α = 3*k+1) (G : Finset α → ℝ)
    (ha : avg (layer k univ) G = a k) (hb : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1)
    (m w : ℝ) (hm : avg (layer k univ) (Y k G) = m)
    (hw : avg (layer k univ) (fun X => lin (coeff k G) X ^ 2) = w) :
    wLo k m ≤ w ∧ w ≤ wHi k m ∧ avg (layer k univ) (U k G) = c k ∧
    avg (layer k univ) (fun X => G X * lin (coeff k G) X) = w ∧
    avg (layer k univ) (fun X => U k G X * lin (coeff k G) X) = w ∧
    avg (layer k univ) (fun X => U k G X ^ 2) ≤ B2 k m w ∧
    avg (layer k univ) (fun X => (U k G X + d k * G X) * lin (coeff k G) X ^ 2) =
      (c k + d k * a k) * w + (1 + d k) * avg (layer k univ) (fun X => lin (coeff k G) X ^ 3) := by
  have hcard : (univ : Finset α).card = 3*k+1 := by rw [card_univ, hn]
  have hne : (layer k (univ : Finset α)).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hL := avg_lin (by omega : k ≤ Fintype.card α) (sum_coeff k G)
  have hf := van_rem hk hn ha
  have hz := (hf.applyT hcard).congr (g := fun X => U k G X - c k - lin (coeff k G) X)
    (T_rem hk hn G)
  have hGL := (hf.recover hne hL hw).2
  obtain ⟨hU,hUL⟩ := hz.recover hne hL hw
  have hG2 : dot (layer k univ) G G = a k := by
    refine Eq.trans ?_ ha
    exact avg_congr fun X hX => by rcases hb X hX with h | h <;> simp [h]
  have hUG : dot (layer k univ) (U k G) G = m := (Spec.comm _ _ _).trans hm
  have he (g : Finset α → ℝ) : dot (layer k univ) (T k univ (rem k G)) g =
      dot (layer k univ) (fun X => U k G X - c k - lin (coeff k G) X) g :=
    dot_congr (T_rem hk hn G) g
  have h := residual_bounds hk hcard hf
  rw [he (rem k G), he (T k univ (rem k G)), Spec.comm _ _ (T k univ (rem k G)), he] at h
  unfold rem at h
  rw [residual_dot hne hL hw ha ha hGL hGL, residual_dot hne hL hw hU ha hUL hGL,
    residual_dot hne hL hw hU hU hUL hUL, hG2, hUG,
    show a k - a k * a k = v k by unfold v; ring] at h
  obtain ⟨hl,hu,hb2⟩ := spectral_scalar hk m w _ h
  refine ⟨hl, hu, hU, hGL, hUL, ?_, projection hk hn hf hw⟩
  simpa only [sq, dot] using hb2

end EMC
