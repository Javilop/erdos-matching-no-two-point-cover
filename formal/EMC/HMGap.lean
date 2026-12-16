module

public import EMC.HMVariance
public import EMC.HMNeighbor

@[expose] public section

namespace EMC.HM
open Finset
variable {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ} {T : Finset (Finset α)}

private lemma strict_gap {a b d q : ℝ} (hd : 0 < d) (hb : 19 ≤ b) (hq : 0 ≤ q)
    (ha : b*a ≤ 11*d) (hqd : d ≤ b*q) (hqm : q ≤ 2*d) :
    (4*q+a)*(q+d) < 16*q*d := by
  have h₁ : b*((4*q+a)*(q+d)) ≤ (4*b*q+11*d)*(q+d) := by
    linarith only [mul_le_mul_of_nonneg_right ha (show 0≤q+d by positivity)]
  have h₂ : (4*b*q+11*d)*(q+d) < b*(16*q*d) := by
    have hg : 0<q := by
      by_contra! h
      have : q=0 := by linarith
      rw [this] at hqd
      linarith
    have h₀ : 0 < (b-15)*q*d := mul_pos (mul_pos (by linarith) hg) hd
    linarith only [mul_nonneg (sub_nonneg.mpr hqd) (sub_nonneg.mpr hqm),
      mul_nonneg (sub_nonneg.mpr hqd) hd.le,h₀]
  exact lt_of_mul_lt_mul_left (h₁.trans_lt h₂) (by linarith)

lemma sparse_gap (hk : 10 ≤ k) (ht : T ⊆ layer k S) (hs : S.card=3*k-1)
    {f : Finset α → ℝ}
    (hf : ∀ A, 0 ≤ f A) (hf' : ∀ A, f A ≤ 1) (seed : 2 ≤ T.card)
    (low : ∀ E ∈ T, (D k:ℝ) ≤ 2*∑ A ∈ layer (k-1) (S \ E), f A)
    (pair : ∀ E ∈ T, ∀ A ⊆ S \ E, ∀ B ⊆ (S \ E) \ A, 1 ≤ f A + f B)
    (cost : 2 * ∑ A ∈ layer (k-1) S, f A ≤ (T.card:ℝ) + D k) :
    2*D k < T.card := by
  have hcard {E} (e : E ∈ T) : (S \ E).card = 2*k-1 := by
    obtain ⟨es,ec⟩ := mem_powersetCard.mp (ht e)
    rw [card_sdiff_of_subset es,hs,ec]
    omega
  obtain ⟨E,e,F,g,hne⟩ := Finset.one_lt_card.mp seed
  have hm {X Y} (hx : X ∈ T) (hy : Y ∈ T) (hh : X ≠ Y) :
      ((S \ X) \ (S \ Y)).Nonempty := by
    obtain ⟨xs,xc⟩ := mem_powersetCard.mp (ht hx)
    obtain ⟨ys,yc⟩ := mem_powersetCard.mp (ht hy)
    by_contra h
    apply hh
    symm
    apply eq_of_subset_of_card_le _ (by omega)
    intro a ha
    by_contra hn
    exact h ⟨a, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ys ha,hn⟩,fun p => (mem_sdiff.mp p).2 ha⟩⟩
  obtain ⟨a,ha⟩ := hm e g hne
  obtain ⟨b,hb⟩ := hm g e hne.symm
  have lower := two_special (show 2≤k by omega) (hcard e) (hcard g)
    sdiff_subset sdiff_subset ha hb hf (pair E e) (pair F g)
  have he : (↑((2*k-2).choose (k-1)) : ℝ)* (↑(2*k-1 : ℕ):ℝ) = (D k:ℝ)*k := by
    exact_mod_cast ratio₁ hk
  let m := (↑(2*k-1 : ℕ):ℝ)
  have hm' : 19 ≤ m := by unfold m;exact_mod_cast (show 19≤2*k-1 by omega)
  have eqm : m=2*(k:ℝ)-1 := by unfold m;rw [Nat.cast_sub (by omega)];push_cast;rfl
  have hqd : (D k:ℝ) ≤ m*T.card := by
    change _ * m = _ at he
    have q := mul_le_mul_of_nonneg_right (show 2*(↑((2*k-2).choose (k-1)):ℝ) ≤ (T.card:ℝ)+D k by
      linarith only [lower,cost]) (show 0≤m by linarith)
    linarith only [q,he,congrArg (fun y : ℝ => y*(D k:ℝ)) eqm]
  have hq := (cs_estimate ht hs hk low hf hf').resolve_right (by omega)
  by_contra! h
  have hcoef : m*(5*(k:ℝ)^4) ≤ 11*(D k:ℝ) := by
    unfold m
    exact_mod_cast row_coeff_bound hk
  have hgap := strict_gap (by exact_mod_cast D_pos (k:=k) (by omega)) hm'
    (Nat.cast_nonneg (α:=ℝ) T.card) hcoef hqd (by exact_mod_cast h)
  have hscale := mul_le_mul_of_nonneg_left cost (show 0 ≤ 4*(T.card:ℝ) + 5*k^4 by positivity)
  linarith only [hq,hgap,hscale]
end EMC.HM
