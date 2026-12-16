module

public import EMC.HMDense
public import EMC.HMGap

@[expose] public section

/-! An integer deficit at the first supercritical layer. -/
namespace EMC.HM
open Finset UniformEMC Marked
variable {n k : ℕ} {i j : Fin n} {J : Finset (Finset (Fin n))}

lemma R_bounds (J : Finset (Finset (Fin n))) (i j : Fin n) (A : Finset (Fin n)) :
    0 ≤ R J i j A ∧ R J i j A ≤ 1 := by
  by_cases h : insert i A ∈ J <;> by_cases q : insert j A ∈ J <;>
    norm_num [R,miss,ind,h,q]

lemma R_pair (h : NoThree J) (hij : i ≠ j) (E : Finset (Fin n)) (e : E ∈ dPart J i j)
    (A : Finset (Fin n)) (ha : A ⊆ ground i j \ E)
    (B : Finset (Fin n)) (hb : B ⊆ (ground i j \ E) \ A) :
    1 ≤ R J i j A + R J i j B := by
  obtain ⟨he,hz⟩ := mem_dPart.mp e
  have he' : E ⊆ ground i j := subset_pair_compl.mpr hz
  have hp := disjoint_test h hij he he' ha hb
  have ha' : A ⊆ (ground i j \ E) \ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨ha hx,fun hg => (mem_sdiff.mp (hb hg)).2 hx⟩
  have hq := disjoint_test h hij he he' (hb.trans sdiff_subset) ha'
  unfold R
  linarith only [hp,hq]

lemma R_total (hk : 10 ≤ k) (hij : i ≠ j) (hu : ∀ X ∈ J, X.card=k)
    (hc : n.choose k ≤ J.card + (n-2).choose k + D k) :
    2 * ∑ A ∈ layer (k-1) (ground i j), R J i j A ≤
    ((dPart J i j).card:ℝ) + D k := by
  have h := card_bookkeeping (by omega : 1 ≤ k) hu hij
  have hsum : (missing J k i j).card + (missing J k j i).card ≤ (dPart J i j).card + D k := by omega
  have hj' : (∑ A ∈ layer (k-1) (ground i j), miss J j A) = (missing J k j i).card := by
    rw [ground,pair_comm]
    exact sum_miss J k j i
  simp only [R, ← sum_div, sum_add_distrib, sum_miss, hj']
  have he : ((missing J k i j).card:ℝ) + (missing J k j i).card ≤
    ((dPart J i j).card:ℝ) + D k := by exact_mod_cast hsum
  linarith only [he]

lemma R_each (hk : 10 ≤ k) (hij : i ≠ j) (h : NoThree J)
    (hs : (ground i j).card=3*k-1)
    (E : Finset (Fin n)) (he : E ∈ layer k (ground i j)) (e : E ∈ J) :
    (D k:ℝ) ≤ 2*∑ A ∈ layer (k-1) (ground i j \ E), R J i j A := by
  have hv := disjoint_mean h hij hs he (show ind J E=1 by simp [ind,e])
  obtain ⟨es,ec⟩ := mem_powersetCard.mp he
  have hc : (layer (k-1) (ground i j \ E)).card = D k := by
    rw [layer,card_powersetCard,card_sdiff_of_subset es,hs,ec,show 3*k-1-k=2*k-1 by omega];rfl
  rw [avg,hc, le_div_iff₀ (by exact_mod_cast D_pos (k:=k) (by omega))] at hv
  linarith only [hv]

/-- At least two outside sets force the full binomial penalty, without a +1. -/
theorem threshold (hn : n=3*k+1) (hk : 10 ≤ k)
    (hi : i.val=0) (hj : j.val=1) (hs : Shifted J) (hu : ∀ X ∈ J, X.card=k)
    (h : NoThree J) (seed : 2 ≤ (dPart J i j).card) :
    J.card + (2*k-1).choose (k-1) ≤ n.choose k - (n-2).choose k := by
  by_contra! hfail
  change n.choose k - (n-2).choose k < J.card + D k at hfail
  have hc : n.choose k ≤ J.card + (n-2).choose k + D k := by omega
  have hij : i ≠ j := by omega
  have hq : (ground i j).card=3*k-1 := by rw [ground_card hij];omega
  have ht : dPart J i j ⊆ layer k (ground i j) := by
    intro E hE
    obtain ⟨hm,hz⟩ := mem_dPart.mp hE
    exact mem_powersetCard.mpr ⟨subset_pair_compl.mpr hz,hu E hm⟩
  have hb := sparse_gap hk ht hq
    (fun A => (R_bounds J i j A).1) (fun A => (R_bounds J i j A).2) seed
    (fun E e => R_each hk hij h hq E (ht e) (mem_dPart.mp e).1)
    (R_pair h hij) (R_total hk hij hu hc)
  exact exclude_many hn hk hi hj J hs hu h hc hb.le

#print axioms threshold
end EMC.HM
