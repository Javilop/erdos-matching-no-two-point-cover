module

public import EMC.SpectralRatio

@[expose] public section

/-! # The mixed-layer operator

Complementation is itself the disjoint average when the sizes add up to the
ground-set size. This expresses the inclusion kernel and its adjoint using
only disjoint averages. -/

open Finset
noncomputable section
namespace EMC
open Spec
variable {α : Type*} [DecidableEq α] {s B : Finset α} {k l j : ℕ}

namespace Spec

theorem K_compl (_hk : k ≤ s.card) (l : ℕ) (f : Finset α → ℝ)
    {X : Finset α} (hX : X ∈ layer k s) :
    K (s.card-k) s (K l s f) X = avg (layer l X) f := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hX
  have he : layer (s.card-k) (s \ X) = {s \ X} := by
    rw [← hc, ← card_sdiff_of_subset hs, layer, powersetCard_self]
  rw [K, he, avg, sum_singleton, card_singleton, Nat.cast_one, div_one, K, Finset.sdiff_sdiff_eq_self hs]

end Spec

theorem avg_inc_marginal (hk : k ≤ s.card) (hl : l ≤ k) (f : Finset α → ℝ) :
    (avg (layer k s) fun X => avg (layer l X) f) = avg (layer l s) f := by
  trans avg (layer k s) (K (s.card-k) s (K l s f))
  · exact avg_congr fun X hX => (K_compl hk l f hX).symm
  rw [show avg (layer k s) (K (s.card-k) s (K l s f)) = _ from
      avg_disj_marginal s k (s.card-k) (by omega) (K l s f)]
  exact avg_disj_marginal s (s.card-k) l (by omega) f

namespace Spec

def mix (k r : ℕ) (s : Finset α) (f : Finset α → ℝ) (X : Finset α) : ℝ :=
  K r s f X + alpha k * K (2*k-1) s (K r s f) X

theorem adj_mix (s : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    dot (layer (k-1) s) (mix k k s g) f =
    dot (layer k s) (mix k (k-1) s f) g := by
  unfold mix
  rw [add, scale, add, scale, dotK s k (k-1), dotK s (2*k-1) (k-1), dotK s (2*k-1) k,
    comm _ (K (k-1) s f) (K k s g)]

theorem lead_mix {r t : ℕ} (hk : 3 ≤ k) (hs : s.card = 3*k-1)
    (hr : r ≤ k) (ht : t ≤ k) (_hj : j ≤ k)
    {f : Finset α → ℝ} (hf : Van s r j f)
    (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer t s) (mix k r s f) (inc B) =
      (signed t (s.card-r) B.card + alpha k * (ratio t k B.card * ratio (2*k-1) (s.card-r) B.card)) *
        dot (layer r s) f (inc B) := by
  have hf' := hf.applyK (l := 2*k-1) (by omega)
  unfold mix
  rw [add, scale, hf.dotK_inc (by omega) hB hc, hf'.dotK_inc (by omega) hB hc,
    hf.dotK_inc (by omega) hB hc, show s.card - (2*k-1) = k by omega]
  -- The second kernel acts on the complementary layer.
  rw [← mul_assoc (signed _ _ _), signed, signed, signed,
    mul_mul_mul_comm ((-1:ℝ)^B.card) (ratio t k _), ← mul_pow, neg_one_mul, neg_neg, one_pow]
  ring

theorem ratio_self (h : j ≤ k) : ratio k k j = 1 :=
  div_self (by exact_mod_cast (Nat.descFactorial_pos.mpr h).ne')

theorem mix_gain (hk : 3 ≤ k) (hs : s.card = 3*k-1) (hj : j ≤ k-1)
    {f : Finset α → ℝ} (hf : Van s (k-1) j f) (hB : B ⊆ s) (hc : B.card ≤ j) :
    dot (layer (k-1) s) (mix k k s (mix k (k-1) s f)) (inc B) =
      gain k B.card * dot (layer (k-1) s) f (inc B) := by
  have h : Van s k j (mix k (k-1) s f) := by
    intro C hC hd
    rw [lead_mix hk hs (by omega) le_rfl (by omega) hf hC hd.le, hf C hC hd, mul_zero]
  rw [lead_mix hk hs le_rfl (by omega) (by omega) h hB hc,
    lead_mix hk hs (by omega) le_rfl (by omega) hf hB hc,
    show s.card - k = 2*k-1 by omega, show s.card - (k-1) = 2*k by omega,
    ratio_self (show B.card ≤ k by omega), ratio_self (show B.card ≤ 2*k-1 by omega)]
  unfold gain signed
  rw [← ratio_trans (k-1) (2*k-1) (show B.card ≤ k by omega),
    ← ratio_trans k (2*k) (show B.card ≤ 2*k-1 by omega)]
  ring

theorem mix_psd (hk : 3 ≤ k) (hs : s.card = 3*k-1) (f : Finset α → ℝ)
    (hf : avg (layer (k-1) s) f = 0) :
    dot (layer k s) (mix k (k-1) s f) (mix k (k-1) s f) ≤
      betaSq k * dot (layer (k-1) s) f f := by
  let T := fun g X => betaSq k * g X - mix k k s (mix k (k-1) s g) X
  have he (g h : Finset α → ℝ) :
      dot (layer (k-1) s) (T g) h = betaSq k * dot (layer (k-1) s) g h -
        dot (layer k s) (mix k (k-1) s h) (mix k (k-1) s g) := by
    unfold T
    rw [sub, scale, adj_mix]
  rw [← sub_nonneg, ← he]
  refine psd T ?_ ?_ f (Van.centered hf)
  · intro g h
    rw [he, he, comm _ g h, comm (layer k s)]
  intro j hj hj' g hg
  refine ⟨_, sub_nonneg.mpr (gain_bound hk hj), hg.lead (fun i => betaSq k - gain k i) ?_⟩
  intro B hB hc
  unfold T
  rw [sub, scale, mix_gain hk hs hj' hg hB hc, sub_mul]

end Spec

theorem mixed_bound (hk : 3 ≤ k) (hs : s.card = 3*k - 1)
    (f : Finset α → ℝ) (hf : avg (layer (k-1) s) f = 0) :
    avg (layer k s) (fun X => (avg (layer (k-1) (s \ X)) f +
      ((k:ℝ)/(4*(2*k-1))) * avg (layer (k-1) X) f)^2) ≤
      (3*((k:ℝ)/(4*(2*k-1))))^2 * (((k:ℝ)-1)*(2*k-1)/(2*k^2)) *
        avg (layer (k-1) s) (fun X => f X ^ 2) := by
  simp only [sq]
  have h := mix_psd hk hs f hf
  unfold betaSq at h
  simp only [sq] at h
  refine le_trans (le_of_eq ?_) h
  apply avg_congr
  intro X hX
  have he := K_compl (show k ≤ s.card by omega) (k-1) f hX
  rw [show s.card-k = 2*k-1 by omega] at he
  unfold mix
  rw [he]
  rfl

end EMC
