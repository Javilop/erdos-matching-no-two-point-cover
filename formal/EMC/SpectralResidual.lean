module

public import EMC.SpectralRatio

@[expose] public section

/-! # Residual estimates on the critical uniform layer -/

open Finset
noncomputable section
namespace EMC.Spec
open Cert

variable {k j : ℕ}

def eig (k j : ℕ) : ℝ := (-1 / ρ k) * signed k (2*k+1) j

theorem eig_two (hk : 3 ≤ k) : eig k 2 = -d k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  rw [eig, signed, ratio_step, ratio_one, Nat.cast_sub (by omega), Nat.add_sub_cancel]
  unfold d ρ
  push_cast
  field_simp

theorem eig_bound (hk : 3 ≤ k) (hj : 2 ≤ j) :
    -d k ≤ eig k j ∧ eig k j ≤ t k := by
  have h : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hd : 0 ≤ d k := by
    unfold d
    have : 0 ≤ (k:ℝ) - 1 := by linarith
    positivity
  have ht : 0 ≤ t k := by
    unfold t
    exact div_nonneg (mul_nonneg hd (by linarith)) (by linarith)
  have htd : t k ≤ d k := by
    rw [t, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hd
  rcases hj.eq_or_lt with he | he
  · rw [← he, eig_two hk]
    constructor <;> linarith
  have e3 : eig k 3 = t k := by
    rw [eig, signed, ratio_step, show 2*k+1-2 = 2*k-1 by omega, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    have h2 := eig_two hk
    rw [eig, signed] at h2
    unfold t
    have ht' : d k = -((-1 / ρ k) * ((-1:ℝ)^2 * ratio k (2*k+1) 2)) := by linarith
    rw [ht']
    ring
  have hh : |eig k j| ≤ t k := by
    rw [← e3, ← abs_of_nonneg (show 0 ≤ eig k 3 by rw [e3]; exact ht)]
    simp only [eig, abs_mul, abs_signed]
    exact mul_le_mul_of_nonneg_left (ratio_antitone (by omega) he) (abs_nonneg _)
  rw [abs_le] at hh
  constructor <;> linarith

variable {α : Type*} [DecidableEq α] {s B : Finset α} {f : Finset α → ℝ}

def T (k : ℕ) (s : Finset α) (g : Finset α → ℝ) (X : Finset α) :=
  (-1 / ρ k) * K k s g X

theorem symmT (s : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    dot (layer k s) (T k s f) g = dot (layer k s) (T k s g) f := by
  unfold T
  rw [scale, scale, dotK]

theorem Van.applyT (hf : Van s k j f) (hs : s.card = 3*k+1) :
    Van s k j (T k s f) := by
  intro B hB hc
  unfold T
  rw [scale, hf.applyK (by omega : k ≤ s.card-k) B hB hc, mul_zero]

theorem Van.dotT_inc (hf : Van s k j f) (hs : s.card = 3*k+1) (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer k s) (T k s f) (inc B) = eig k B.card * dot (layer k s) f (inc B) := by
  unfold T
  rw [scale, hf.dotK_inc (by omega) hB hc, show s.card-k = 2*k+1 by omega, ← mul_assoc]
  rfl

theorem residual_psd (hs : s.card = 3*k+1) (hf : Van s k 2 f) (x y z : ℝ)
    (h : ∀ j, 2 ≤ j → 0 ≤ x + y * eig k j + z * (eig k j)^2) :
    0 ≤ x * dot (layer k s) f f + y * dot (layer k s) (T k s f) f +
      z * dot (layer k s) (T k s f) (T k s f) := by
  let P := fun (g : Finset α → ℝ) X => x * g X + y * T k s g X + z * T k s (T k s g) X
  have he (g u : Finset α → ℝ) :
      dot (layer k s) (P g) u = x * dot (layer k s) g u +
        y * dot (layer k s) (T k s g) u + z * dot (layer k s) (T k s u) (T k s g) := by
    unfold P
    rw [add, add, scale, scale, scale, symmT _ _ (T k s g)]
  rw [← he]
  refine psd P ?_ ?_ f hf
  · intro g u
    rw [he, he, comm _ g u, symmT _ _ g, comm _ (T k s u) (T k s g)]
  intro i hi _ g hg
  refine ⟨_, h i hi, hg.lead (fun j => x + y * eig k j + z * (eig k j)^2) ?_⟩
  intro B hB hc
  unfold P
  rw [add, add, scale, scale, scale, (hg.applyT hs).dotT_inc hs hB hc, hg.dotT_inc hs hB hc]
  ring

theorem residual_bounds (hk : 3 ≤ k) (hs : s.card = 3*k+1) (hf : Van s k 2 f) :
    -d k * dot (layer k s) f f ≤ dot (layer k s) (T k s f) f ∧
    dot (layer k s) (T k s f) f ≤ t k * dot (layer k s) f f ∧
    dot (layer k s) (T k s f) (T k s f) ≤
      (t k - d k) * dot (layer k s) (T k s f) f + d k * t k * dot (layer k s) f f := by
  have h₁ := residual_psd hs hf (d k) 1 0 (fun j hj => by linarith [(eig_bound hk hj).1])
  have h₂ := residual_psd hs hf (t k) (-1) 0 (fun j hj => by linarith [(eig_bound hk hj).2])
  have h₃ := residual_psd hs hf (d k * t k) (t k - d k) (-1) (fun j hj => by
    obtain ⟨l,u⟩ := eig_bound hk hj
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)])
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩

theorem residual_quadratic (hk : 3 ≤ k) (hs : s.card = 3*k+1) (hf : Van s k 2 f) :
    Van s k 3 (fun X => T k s f X - (-d k) * f X) := by
  rw [← eig_two hk]
  exact hf.lead (eig k) (fun _ => hf.dotT_inc hs)

end EMC.Spec
